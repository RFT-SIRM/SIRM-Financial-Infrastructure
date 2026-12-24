# ARITHION integration: independent financial arithmetic audit

**Status:** initial CI integration. The pinned ARITHION verifier is an independent audit layer for selected exact arithmetic certificates. It is not part of the financial runtime or the normative protocol.

## Decision

Keep the three existing responsibilities separate:

1. **Lean 4.33.1** remains the normative SIRM specification and proves the stated financial invariants for its abstract models.
2. **Rust** remains the deterministic reference implementation. Its behavior is compared with the committed Python reference traces and tested for overflow, rejection atomicity, replay, and other implementation properties.
3. **ARITHION v0.2.1** runs as a separately pinned verifier in CI. It checks concrete, closed rational equalities derived from the existing financial reference traces with both its primary Q-equality kernel and its independent Fraction-based verifier.

The first integration deliberately changes no Lean financial definition, Rust transaction behavior, wire format, signature policy, or state commitment. It adds a third arithmetic cross-check around the existing test evidence.

## Existing research use

The ARITHION application in [General-Field-Theory](https://github.com/RFT-SIRM/General-Field-Theory) is the established integration precedent. That repository pins ARITHION v0.2.1 at commit [`57f6454d4caecd32f795beae703561c881d8bdf8`](https://github.com/RFT-SIRM/ARITHION/tree/57f6454d4caecd32f795beae703561c881d8bdf8) and uses its exact Gaussian-rational matrices, SU(2) checks, and dual proof-object verification to recheck stored polynomial values. Its own documentation is explicit that ARITHION checks those values; it does not derive the trace calculation.

That work concerns finite graph field operators and exact mathematical certificates. It is not a laboratory measurement or a physical field experiment. No Riemann-zeta or Riemann-hypothesis result is imported into this financial integration.

## Initial financial verification slice

The CI script `scripts/arithion_finance_verify.py` consumes the same committed reference traces that the existing Rust differential tests consume.

| Financial area | Input | ARITHION certificate |
|---|---|---|
| Cross-network migration | Every final state in `engineering/ledger_core/results/migration_trace_v0.json` | `total_source × numerator = total_target × denominator + dust` |
| Fee transfer | Every accepted fee operation in `engineering/ledger_core/results/fee_trace_v0.json` | `net_amount + fee_amount = gross_amount` |
| Genesis policy | The selected 13,090 ppm rate and documented 1,000,000,000,000-unit example | Exact rate identity and `founder_allocation + unallocated = genesis_total` |

Each certificate uses the ARITHION Q-equality v0.2 kernel with an **empty assumption context**. The generated proof object is accepted independently by:

- `arithion.core.proof_object_v2.loads_proof` (the primary checker path);
- `arithion.core.independent_proof_verifier_v2.verify_proof_bytes` (the separate Fraction-based verifier).

The script requires both results to be unconditional and their proof-object digests to match. It checks the pinned package version and prints the number of certificates accepted in each category.

For migration, the strict inequality `dust < denominator` is checked separately as an integer condition. ARITHION's current Q-equality kernel does not prove inequalities, quotient/remainder semantics, or the Rust implementation's refinement. The Lean theorem and existing Rust/Python differential checks remain responsible for those claims.

## Integrated machine checkpoint verification

The same CI audit now reads both committed integrated-machine traces:

- `engineering/ledger_core/results/integrated_trace_v0.json`;
- `engineering/ledger_core/results/integrated_resolve_trace_v0.json`.

Together they contain 702 final machine snapshots and 52,953 requests. For every final snapshot and every asset, ARITHION independently checks the exact equalities:

- `minted = burned + outstanding`;
- `sum(account balances) = outstanding`;
- `sum(pending escrow amounts) = designated vault balance`.

For every snapshot it also checks the cumulative migration identity
`total_source × numerator = total_target × denominator + dust`. The strict
`dust < denominator` condition is checked separately as an exact integer
comparison because the current ARITHION Q-equality kernel does not prove
inequalities.

On the current committed corpus this adds 2,808 supply certificates, 1,404
escrow-backing certificates, and 702 integrated-migration certificates.
Together with the original migration, fee, and genesis checks, the audit
verifies 8,715 certificates through both verifier paths (17,430 acceptances).

These ARITHION checks are against final snapshots, not a proof of every
individual transition. The existing Lean replay and Rust differential tests
remain the per-request checks for their fixed traces. No runtime financial
logic, ledger format, or authority boundary is changed by this stage.

## Why this is the right first integration

- It adds an independent implementation of exact arithmetic checking without moving financial authority out of Lean.
- It targets two nontrivial financial mechanisms already exercised by the repository: migration residual carry and fee splitting.
- It reuses committed reference traces and does not introduce a second source of transaction fixtures.
- It is pinned to an immutable ARITHION release commit, not a moving branch.
- It runs inside the existing required Rust assurance job, so the current required check fails if the ARITHION audit fails. No new branch-protection rule or separate CI workflow is needed.
- ARITHION is installed only in the CI test environment. Rust production code does not link to Python or ARITHION.

## Language and module boundaries

No rewrite is recommended.

- **Lean 4.33.1:** financial state, transition relations, authorization predicates, and mathematical invariants.
- **Rust:** deterministic execution, checked `u128` arithmetic, request processing, and wire handling.
- **Python 3.12:** existing independent reference traces and the new CI certificate generator.
- **ARITHION Python package:** exact rational expression construction and independent certificate verification.

ARITHION's bounded source language is not a replacement for Lean's dependent financial models or Rust's execution engine. Its current Q-equality kernel is intentionally narrower than the full ARITHION exact-mathematics core. There is no need to move the ledger, authorization, signatures, hashing, or state machine into ARITHION.

## Explicit trust boundary

This integration **does not** establish:

- universal correctness of the Rust implementation or a Rust-to-Lean refinement theorem;
- authorization correctness beyond the existing Lean and Rust checks;
- signature security, key custody, hash collision resistance, or state-root correctness;
- database atomicity, crash durability, concurrency safety, consensus safety/liveness, or network availability;
- correctness of every possible transaction from a finite set of traces;
- legal enforceability, custody, reserves, redemption, or production readiness.

ARITHION's proof-object SHA-256 digest is an integrity check, not a digital signature or an identity attestation. Its empty-context certificate proves only the concrete rational equality encoded in that certificate. The independent verifier is a second implementation, not a proof that both Python implementations are machine-verified.

A green CI run therefore means that the specified Lean build, Rust tests, static audits, and this bounded arithmetic certificate audit passed on the exact commit. It does not mean 100% security or absence of all defects.

## Reproduction

The financial CI checks out ARITHION v0.2.1 at the fixed commit above and runs:

```bash
python3 -m pip install --no-deps ./external/ARITHION
python3 scripts/arithion_finance_verify.py
```

The script expects the migration and fee reference traces to have been regenerated by the existing Python-reference step first. The package is Apache-2.0 and is used as an external pinned test dependency; no ARITHION source is copied into the BUSL-1.1 financial repository.


## ARITHION typed source-language financial formulas

The integration contains an executable source module at arithion/financial_core.ar.
CI compiles it with arithion.language.compile_sources, evaluates its typed
closures, and applies those closures to canonical integer values from the
committed financial traces. Additions, multiplications and equalities in the
listed identities are written in ARITHION source syntax and executed by its
typed core evaluator.

The source module defines exact rational formulas for fee decomposition,
per-asset supply conservation, four-holder reconciliation, cumulative
migration conservation, each accepted migration step's carried-dust equation,
genesis rate allocation, the unallocated pool, and three-ID escrow reserve
aggregation against the vault balance.

The formulas are exercised over the final holder-ledger state and founder
boundary vectors, every accepted fee operation, every accepted migration
step, and all 702 integrated-machine final snapshots. The integration also
retains closed proof-object checks through both independent ARITHION
proof-object verifier paths.

Language boundary: the current source grammar has Rat, Bool and function
types, but no integer division, remainder operator, inequalities or u128
type. Quotient/remainder selection, positivity, residual bounds and overflow
conditions therefore remain checked by the existing Python, Rust and Lean
paths. The Python source compiler/evaluator is executable and tested, but
its arbitrary-input refinement to the Lean source-language model is not yet
proved. A successful source-language run is not by itself a Lean theorem or
a kernel-checked proof object.


## Operation-level arithmetic and double-entry checks

The typed source module also defines balance increase/decrease identities,
two-account conservation and a signed journal balance identity. The verifier
now replays the complete 3,000-operation holder-ledger trace, including each
accepted transfer, issue and burn, and checks supply and holder reconciliation
after every operation and at each stored checkpoint.

The 4,000-operation fee trace is replayed in full. Every accepted fee is
decomposed into net and fee, each non-self transfer leg is checked against its
before/after balances, and each leg is checked as a signed debit plus credit
equal to zero. The verifier also checks every operation's outcome code,
rejected-operation atomicity, checkpoints and final balances.

The standalone escrow, pooled time-lock and dispute-freeze corpora are each
replayed over all 1,500 episodes. Successful deposits and settlements are
checked as exact source/destination balance moves; final holder balances are
reconciled against issued amounts, and the escrow vault is checked against
the exact pending amount for each asset. The time-lock and dispute replays
also check deadlines, monotone clock transitions, final phases and permanent
dispute filings. The dispute replay rejects settlement of a frozen record.

Eleven deliberately incorrect arithmetic inputs are negative controls. The
typed evaluator must return false for each altered balance, supply, fee,
migration, genesis, vault or signed-journal identity. This tests rejection
behavior in addition to successful examples.

The signed source-language checks validate the arithmetic of actual transfer
legs. The abstract per-asset JournalEntry and postJournal preservation theorem
remain in SIRM/Accounting.lean; the repository still does not expose a
standalone production journal-posting engine or a journal event trace.
Authorization, signatures, concurrency, persistence and the Rust/Lean
refinement boundary remain separate concerns.


Clock values are parsed separately from natural-number financial amounts. The
standalone time-lock and dispute corpora deliberately include 49 attempts to
advance the clock to -1; each carries the reference outcome `t` (not strictly
forward). The verifier now preserves those signed inputs and counts the
rejected negative-time attempts instead of treating them as malformed ledger
amounts. No reference trace or state-machine rule is changed.
