//! The loop-only decision core called by `sirm_codec` for threshold/key checks, nonce decisions,
//! migration arithmetic, and checked integer operations. Charon/Aeneas extracts this crate to Lean;
//! eleven specifications of the extracted functions are proved in `refinement/lean` and checked in CI
//! (see `refinement/README.md`). The translation is trusted, and the surrounding financial machine
//! remains covered by differential tests rather than an end-to-end Rust-to-Lean refinement proof.
//!
//! `valid[i]` says that the signature set holds a verified signature for index `i` under a permitted
//! suite; the caller computes it (the verifier is abstract in the Lean model).

#[derive(Clone, Copy)]
pub struct Key {
    pub suite: u16,
    pub key: u64,
}

/// No key value is registered at two indices (`KeysDistinct` in `ThresholdAuth.lean`).
pub fn keys_distinct(keys: &[Key]) -> bool {
    // no `return` inside the nested loops: Aeneas does not support that yet, so a flag is used
    let mut distinct = true;
    let mut i = 0;
    while i < keys.len() {
        let mut j = i + 1;
        while j < keys.len() {
            if keys[i].key == keys[j].key {
                distinct = false;
            }
            j += 1;
        }
        i += 1;
    }
    distinct
}

/// Number of indices with a valid signature (`validIndices` length in `ThresholdAuth.lean`).
pub fn count_valid(valid: &[bool]) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < valid.len() {
        if valid[i] {
            n += 1;
        }
        i += 1;
    }
    n
}

/// k-of-n decision: `0 < k` and `k <= count` (`thresholdAccepts`).
pub fn accepts(valid: &[bool], k: usize) -> bool {
    k > 0 && k <= count_valid(valid)
}

/// What the integrated pipeline does with a request nonce, given the sender's expected nonce.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum NonceClass {
    /// The nonce is behind the counter, or equals a counter that has reached `u64::MAX` and cannot advance.
    Stale,
    /// The nonce is ahead of the counter.
    Future,
    /// The nonce equals the counter and the counter can advance.
    Proceed,
}

/// Order of the checks of `IntegratedPipeline.processCapped` (with `N = 2^64 - 1`) after the request-id
/// lookup: stale, then future, then the ceiling.
pub fn nonce_class(request: u64, expected: u64) -> NonceClass {
    if request < expected {
        NonceClass::Stale
    } else if request > expected {
        NonceClass::Future
    } else if expected == u64::MAX {
        NonceClass::Stale
    } else {
        NonceClass::Proceed
    }
}

/// The counter after an accepted or denied-and-cached request; only called when `nonce_class` said `Proceed`.
pub fn next_nonce(expected: u64) -> u64 {
    expected + 1
}

/// The migration accumulator `amount * num + dust`, or `None` when either step overflows `u128`
/// (the `checked_mul` / `checked_add` pair of the validation, written without them so that Aeneas can extract it).
pub fn migrate_acc(amount: u128, num: u128, dust: u128) -> Option<u128> {
    if num != 0 && amount > u128::MAX / num {
        None
    } else {
        let prod = amount * num;
        if dust > u128::MAX - prod {
            None
        } else {
            Some(prod + dust)
        }
    }
}

/// `a + b`, or `None` when the sum exceeds `u128::MAX` (the `checked_add` decision written with a comparison).
pub fn add_ok(a: u128, b: u128) -> Option<u128> {
    if a > u128::MAX - b {
        None
    } else {
        Some(a + b)
    }
}

/// `a - b`, or `None` when `b > a` (the `checked_sub` decision written with a comparison).
pub fn sub_ok(a: u128, b: u128) -> Option<u128> {
    if b > a {
        None
    } else {
        Some(a - b)
    }
}

/// `x + 1`, or `None` at `u64::MAX` (the `checked_add(1)` decision on a nonce).
pub fn succ_ok(x: u64) -> Option<u64> {
    if x == u64::MAX {
        None
    } else {
        Some(x + 1)
    }
}

/// Released amount and carried remainder: `(acc / den, acc % den)`; `den` must not be zero.
pub fn migrate_split(acc: u128, den: u128) -> (u128, u128) {
    (acc / den, acc % den)
}


/// Exact product of two u128 values, returned as (high, low) 128-bit halves.
/// The 64-bit limbs keep every partial product within u128.
pub fn wide_mul(a: u128, b: u128) -> (u128, u128) {
    const BASE: u128 = 1u128 << 64;

    let a0 = a % BASE;
    let a1 = a / BASE;
    let b0 = b % BASE;
    let b1 = b / BASE;

    let p00 = a0 * b0;
    let p01 = a0 * b1;
    let p10 = a1 * b0;
    let p11 = a1 * b1;

    let q00 = p00 / BASE;
    let r00 = p00 % BASE;
    let q01 = p01 / BASE;
    let r01 = p01 % BASE;
    let q10 = p10 / BASE;
    let r10 = p10 % BASE;

    let middle = q00 + r01 + r10;
    let middle_high = middle / BASE;
    let middle_low = middle % BASE;

    let low = r00 + middle_low * BASE;
    let high = p11 + q01 + q10 + middle_high;
    (high, low)
}

/// Add a u128 to a two-word value. None means the result needs 257 bits.
pub fn wide_add(high: u128, low: u128, addend: u128) -> Option<(u128, u128)> {
    let (next_low, carry) = low.overflowing_add(addend);
    if carry {
        if high == u128::MAX {
            None
        } else {
            Some((high + 1, next_low))
        }
    } else {
        Some((high, next_low))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn k(key: u64) -> Key {
        Key { suite: 2, key }
    }

    #[test]
    fn distinct() {
        assert!(keys_distinct(&[]));
        assert!(keys_distinct(&[k(1), k(2), k(3)]));
        assert!(!keys_distinct(&[k(1), k(2), k(1)]));
    }

    #[test]
    fn threshold() {
        assert!(!accepts(&[true, true], 0));
        assert!(accepts(&[true, false, true], 2));
        assert!(!accepts(&[true, false, true], 3));
        assert!(!accepts(&[], 1));
    }

    #[test]
    fn nonce_classes() {
        assert_eq!(nonce_class(3, 5), NonceClass::Stale);
        assert_eq!(nonce_class(7, 5), NonceClass::Future);
        assert_eq!(nonce_class(5, 5), NonceClass::Proceed);
        assert_eq!(nonce_class(u64::MAX, u64::MAX), NonceClass::Stale);
        assert_eq!(nonce_class(u64::MAX - 1, u64::MAX), NonceClass::Stale);
        assert_eq!(nonce_class(u64::MAX, u64::MAX - 1), NonceClass::Future);
        assert_eq!(nonce_class(u64::MAX - 1, u64::MAX - 1), NonceClass::Proceed);
        assert_eq!(next_nonce(u64::MAX - 1), u64::MAX);
    }

    #[test]
    fn add_ok_agrees_with_checked_add() {
        let vals = [
            0u128,
            1,
            2,
            1 << 64,
            u128::MAX / 2,
            u128::MAX - 1,
            u128::MAX,
        ];
        for &a in &vals {
            for &b in &vals {
                assert_eq!(add_ok(a, b), a.checked_add(b), "{a} {b}");
            }
        }
    }

    #[test]
    fn succ_ok_agrees_with_checked_add() {
        for x in [0u64, 1, 2, u64::MAX / 2, u64::MAX - 1, u64::MAX] {
            assert_eq!(succ_ok(x), x.checked_add(1), "{x}");
        }
    }

    #[test]
    fn sub_ok_agrees_with_checked_sub() {
        let vals = [
            0u128,
            1,
            2,
            1 << 64,
            u128::MAX / 2,
            u128::MAX - 1,
            u128::MAX,
        ];
        for &a in &vals {
            for &b in &vals {
                assert_eq!(sub_ok(a, b), a.checked_sub(b), "{a} {b}");
            }
        }
    }

    #[test]
    fn wide_mul_matches_fixed_256_bit_vectors() {
        let vectors = [
            (
                0xffffffffffffffffffffffffffffffffu128,
                0xffffffffffffffffffffffffffffffffu128,
                0xfffffffffffffffffffffffffffffffeu128,
                0x00000000000000000000000000000001u128,
            ),
            (
                0xffffffffffffffffffffffffffffffffu128,
                0x00000000000000000000000000000000u128,
                0x00000000000000000000000000000000u128,
                0x00000000000000000000000000000000u128,
            ),
            (
                0x00000000000000010000000000000000u128,
                0x00000000000000010000000000000000u128,
                0x00000000000000000000000000000001u128,
                0x00000000000000000000000000000000u128,
            ),
            (
                0xffffffffffffffffffffffffffffffffu128,
                0x00000000000000000000000000000002u128,
                0x00000000000000000000000000000001u128,
                0xfffffffffffffffffffffffffffffffeu128,
            ),
            (
                0x00000000000000000000000000000003u128,
                0x00000000000000000000000000000005u128,
                0x00000000000000000000000000000000u128,
                0x0000000000000000000000000000000fu128,
            ),
            (
                0x80000000000000000000000000000000u128,
                0xffffffffffffffffffffffffffffffffu128,
                0x7fffffffffffffffffffffffffffffffu128,
                0x80000000000000000000000000000000u128,
            ),
            (
                0x3a4d6dcab7c6714429213d6b4befa001u128,
                0x0037e2ec61317012270f18031123192bu128,
                0x000cba50c6fe41b2c6626f92fa0855f3u128,
                0x5fbdb5c9fb7ceef38f290ed61902f92bu128,
            ),
            (
                0x9733777ff388e9e340fe3300495a59eeu128,
                0x6ef586a772ebc23b1f1ed06d50e718bfu128,
                0x418921222f18fea69ddc6af10cf0f57fu128,
                0x58f11a5bbb7c76026f0c2b0eb8996892u128,
            ),
            (
                0xb44bf1bada1b85e67ee3d95b189e9c5cu128,
                0x71718ee2d38a391a6e5b137230786facu128,
                0x4fe57fdb0ddd69958012d5af45455807u128,
                0x6e44ffe53675edbedc964583db7cf1d0u128,
            ),
            (
                0xb8a9952c18d9c7f134d5bf08d513bd4cu128,
                0xc48234f5ed9bf754a348602df2eff793u128,
                0x8dbfc2875b69941c0b092ad72a87f5a2u128,
                0x1db4ec01cd99c018c18e9463f7ee06a4u128,
            ),
            (
                0xa465ac6d6ddabda3116e341fac614df8u128,
                0x3aab44600bff41cb164fae4d5ecdfe5au128,
                0x25ad04e3a79df43a9aba4907c3099586u128,
                0x06bb94ce0f30721632e9884fa5297930u128,
            ),
            (
                0x2d5494eb0b16a4e01c5f13209ce8d3c8u128,
                0x4d1b20f3c9e5a61f18ef15fe7322dc40u128,
                0x0da73e8c24c6ca794374833d2cacce45u128,
                0x850ee4b21e58984c3d1fc57e48c4d200u128,
            ),
            (
                0x2ad793897a1908b77c295a38dcd32efbu128,
                0x47f22ce7bd2e9fd685d0d73b0ffd4441u128,
                0x0c0a51386e5d1487680e5489143247adu128,
                0xd362726eb853ef19d5aa40674d2899bbu128,
            ),
            (
                0x0cd14e5b66a512006c2bdf9a6c194e71u128,
                0x753d07eb9a6b138694f811f202828491u128,
                0x05deb714f6b399de3a57ca3de0a70bc3u128,
                0xdaca215dae8d1d35d502057cfe29b201u128,
            ),
            (
                0xef7a518430ad3b2ec1e8aac1889630c8u128,
                0x9c5067785e74705a62c9c47aa06b18e5u128,
                0x9239c0b0d77702350ba3a8bca8d9e607u128,
                0x8b6c5282b6deb9b08b593880a68462e8u128,
            ),
            (
                0xafb62d5c04856608b97fd3b3bc6fa6b8u128,
                0xfcacaaf8e41419007c31de7c49fec652u128,
                0xad6dd866dd6d7200ba56b83310b13649u128,
                0xfcaf0b616f08750eb79ff1c29945b6f0u128,
            ),
            (
                0x6ac13d20d1dfabd882da40f8a2a2e8d8u128,
                0xcfdabbb296669abbf08c4dc22ca6f285u128,
                0x56ad7741386211e2ec844af7444c4df3u128,
                0x28f7cdb4b10d065f3f99ac429acf2838u128,
            ),
            (
                0x3c05a0d65e9a9226dd0db395574d40bdu128,
                0xfe3e9e3e5f4eaaa159d3bbb34c535d29u128,
                0x3b9c440bbec211286434cde0fef998aau128,
                0xc1d971cecd6ff4857ada940d252b0745u128,
            )
        ];
        for (a, b, expected_high, expected_low) in vectors {
            assert_eq!(wide_mul(a, b), (expected_high, expected_low), "{a:#x} * {b:#x}");
        }
    }

    #[test]
    fn wide_add_tracks_carry_and_rejects_257_bit_overflow() {
        let m = u128::MAX;
        assert_eq!(wide_add(0, m, 1), Some((1, 0)));
        assert_eq!(wide_add(m - 1, m, 1), Some((m, 0)));
        assert_eq!(wide_add(m, m, 1), None);
        assert_eq!(wide_add(7, 12, 3), Some((7, 15)));
        assert_eq!(wide_add(3, m, m), Some((4, m - 1)));
    }

    #[test]
    fn migrate_arithmetic_agrees_with_checked_ops() {
        let vals = [
            0u128,
            1,
            2,
            3,
            7,
            1 << 64,
            u128::MAX / 2,
            u128::MAX - 1,
            u128::MAX,
        ];
        for &a in &vals {
            for &n in &vals {
                for &d in &vals {
                    assert_eq!(
                        migrate_acc(a, n, d),
                        a.checked_mul(n).and_then(|p| p.checked_add(d)),
                        "{a} {n} {d}"
                    );
                }
            }
        }
        for &acc in &vals {
            for &den in &vals[1..] {
                assert_eq!(migrate_split(acc, den), (acc / den, acc % den));
            }
        }
    }
}
