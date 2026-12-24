# Testing and Verification

## Pinned Lean build

The CI workflow pins Lean 4.33.1 and Mathlib v4.33.1 and explicitly runs:

- `lake build` for the normative `SIRM` target;
- `lake test` for the `SIRMTests` theorem-level regression library.

## What the theorem-level regression suite checks

`SIRMTests.lean` instantiates the formal model with three accounts and two assets. It checks:

- initial per-asset holdings/supply reconciliation;
- a funded transfer and its exact resulting balances;
- proof that an over-funded transfer request does not satisfy the transition precondition;
- successful proof-carrying transfer and preservation of reconciliation;
- successful proof-carrying holder burn and proof that an excessive burn does not satisfy its precondition;
- self-transfer behavior;
- non-interference with another asset;
- issuance and corresponding outstanding-supply increase;
- a holder-bounded burn and corresponding supply decrease;
- exact founder-allocation arithmetic;
- a concrete use of the balanced journal conservation theorem;
- a separate four-account general ledger (including an unmapped control account), with holder/subledger agreement preserved by a matching transfer journal;
- an authorized transfer → issuance → burn trace, with a reachability proof and final holdings/supply reconciliation theorem;
- holder issuance and burn journal tests using the unmapped demo control account, checking per-asset journal balance, aggregate signed-ledger conservation, mapped subledger agreement, and the exact control-account postings;
- an integrated financial-machine trace executing transfer → issuance → burn, proving reachability, holder/supply reconciliation, mapped subledger agreement, aggregate signed-ledger conservation relative to the opening ledger, and exact Alice, treasury and control balances.

Because the test driver is a Lean library, `lake test` succeeds only if these statements and proof terms compile. The tests are theorem-level regression checks, not a runtime node test or a randomized fuzz campaign. The demo authorization policy is illustrative only; it does not select a production ownership, key, role, threshold, or governance scheme.

The account-control and issuer-scope regression cases additionally verify:

- authority issue scopes bind the exact issuer and recipient, asset, and amount limit;
- account control is a separate finite relation and is not inferred from an authority grant;
- a grant without account control is rejected, and account control without the exact operation grant is rejected;
- Treasury may issue to Alice under a Treasury-to-Alice grant while Treasury controls only the issuer account;
- the registry-backed financial trace uses the combined control-plus-grant policy for transfer, issue, and burn;
- issuance credits the recipient and increases outstanding supply; it does not debit the issuer account.

## Per-principal migration nonce and replay-protection regressions

The `SIRMTests.lean` suite compiles a replay-protected two-step migration and negative nonce cases:

- the first authorized migration is admitted with the initial nonce zero;
- the same principal's next expected nonce advances to one in the very same state as the first migration;
- a second authorized migration is admitted with nonce one and advances the expected nonce to two;
- replaying the old nonce zero after the first step is rejected;
- submitting a future nonce two before nonce one is consumed is rejected;
- another principal's nonce remains unchanged across both transitions;
- the reachable-state theorem preserves the underlying holder/supply, mapped holder/GL, aggregate signed GL, and residual conservation invariants.

The model uses an unbounded Lean `Nat` and scopes sequences to the migration machine. It does not prove global replay protection for every protocol operation, persistent runtime storage, concurrent transaction ordering, signature verification, or idempotent replay responses.

## Global financial operation nonce regressions

The `SIRM.ReplayProtectedFinancialMachine` test driver exercises one shared per-principal nonce across the three operation families admitted by `AuthorizedFinancialStep`: transfer, issue and burn. It checks initial nonce zero, exact-next acceptance, one-step increment, other-principal isolation, stale replay rejection and future-nonce rejection. The reachable-state theorem retains holder/supply reconciliation, mapped holder/GL agreement and aggregate signed-GL conservation.

A finite Python model checker additionally explores every order-preserving interleaving of three operation families for two principals (720 schedules), including cross-family replay attempts. This is a finite nonce-scheduling check, not a Lean proof or a runtime implementation test. The abstract Lean machine records successful admitted transitions only and uses unbounded `Nat`; persistent nonce storage, signature verification, concurrent runtime atomicity, idempotent responses and failed-request nonce policy remain outside scope.

## Transaction-envelope finite model check

`scripts/model_check_transaction_envelope.py` exhaustively checks a small linearized request processor: three distinct requests racing for one principal nonce, exact retries, request-ID/body conflicts, reordered consecutive nonces with fair retries, two-principal isolation, cached authorization denial, and all-or-none write-set patterns. The request-ID receipt is checked before nonce validation; nonce mismatches are not cached; deterministic authorization rejections are cached but do not consume a nonce; successful financial effect, nonce increment, and success receipt are one abstract transition.

The model is finite Python computation, not a Lean theorem, database isolation test, distributed linearizability proof, crash-durability test, or production signature/canonical-encoding implementation. Exact payload equality is modeled with typed tuples only. Detailed scope and calculated counts are in `engineering/transaction_envelope/MODEL_SCOPE.md`.

## Typed financial transaction-envelope regressions

`SIRM.FinancialTransactionEnvelope` adds a typed request payload whose operation constructor fixes every transfer, issue, or burn parameter. The theorem driver compiles a concrete authorized transfer and checks:

- a successful request requires an unused request ID and the principal's exact next nonce;
- successful execution stores the exact typed request and its accepted response under the request ID;
- the response records the accepted nonce and next nonce, and receipt invariants preserve those bindings at every reachable state;
- an exact retry is checked against the stored request before any nonce check, returns the stored response, and leaves financial state, nonce, GL, and receipt cache unchanged;
- reusing an occupied request ID with a different typed payload cannot form a successful transition;
- a second request from the same principal cannot commit at the nonce consumed by the first operation, even when the request ID and operation payload differ;
- a stale/future nonce with a new request ID cannot form a successful transition;
- the reachable envelope machine preserves holder/supply reconciliation, mapped holder/GL agreement, and aggregate signed-GL conservation.

The Lean envelope formalizes successful-operation receipts and exact retry behavior. The follow-on `SIRM.FinancialTransactionDenials` layer now also caches deterministic authorization denials at the exact current nonce, without consuming that nonce or changing financial state. A denial retry returns the original stored response before nonce validation, even after another request ID has subsequently advanced the principal nonce. A separate regression re-instantiates the transition relation with a replacement policy and uses a new request ID at the still-unconsumed nonce. Policy update itself is not a transition in the machine: each verified machine is built with one fixed policy parameter.

The Lean model does not yet define canonical byte encoding or cryptographic payload hashes, prove production persistence, locking/CAS, database isolation, crash durability, or runtime refinement. It caches authorization and insufficient-funds denials; expiry, signature, and other failure classes still need explicit response semantics. Nonce mismatch is a rejected predicate rather than a state-changing transition; an exact receipt replay remains valid even though its nonce is now stale.

## Cached authorization-denial regressions

`SIRMTests.lean` and the processor machine prove a concrete denial path: an unauthorized transfer at the current nonce stores a denial receipt; balances, GL and nonce remain unchanged; a new request ID can succeed at that same nonce when the transition relation is re-instantiated with an updated policy parameter (policy mutation is not modeled as an in-machine state transition); the original request ID continues to return its stored denial after the successful request advances the nonce. The reachable-state invariant preserves the success/denial cache disjointness, denial request-ID binding, expected nonce and operation-family reason tag.

The transition relation deliberately does not cache stale/future nonce mismatches. Other business failures beyond the explicitly modeled insufficient-funds cases remain outside this denial-cache layer.


## Cached insufficient-funds regressions

The `FinancialTransactionDenials` processor also caches insufficient-funds business denials for an authorized transfer whose source differs from its destination and whose source balance is too small, and for an authorized burn whose holder balance is too small. The regression suite checks that:

- the failure is classified only after authorization succeeds;
- self-transfers are not classified as insufficient-funds failures, because the existing transfer relation explicitly permits them without a debit;
- issuance is outside this failure class because it mints units rather than debiting a holder;
- a failure receipt is admitted only at the exact current nonce and an unused request ID;
- balances, GL, and every principal nonce remain unchanged;
- the exact request ID/payload returns the stored `insufficientFundsRejected` response;
- stale/future nonce requests are not cached; and
- the reachable processor invariant continues to preserve financial conservation, receipt consistency, and success/denial cache disjointness.

This is an abstract Lean state-transition model. It does not yet cache expiry, signature, request-format, policy-version, or other failure classes, and it does not establish persistence or runtime atomicity.

## Lint and runtime tests

Linting is explicitly disabled in CI until a linter driver is added. Runtime/property/fuzz tests for an executable reference implementation are not yet present. These are separate requirements and must not be described as passed.

## Reproducibility

A green run must be tied to the exact commit SHA and pinned toolchain. An absent test driver, skipped test command, or empty build is not accepted as a passing test result.

### Account-control theorem traceability

The following theorem-level regressions are compiled by `lake test`:

- `registryGrantWithoutAccountControlIsDenied` rejects an authority grant when the principal does not control the relevant account.
- `registryAccountControlWithoutGrantIsDenied` rejects account control when the exact operation grant is absent.
- `controlledTreasuryMayIssueToUncontrolledAlice` permits the explicitly granted Treasury-to-Alice issuance without requiring Treasury to control Alice's recipient account.

## Typed registry regression cases

The `SIRMTests.lean` suite additionally compiles the following cases:

- account and asset identifiers are distinct finite types and instantiate the existing holdings model;
- account classification is retrievable from the typed account registry;
- asset decimal metadata determines a positive base-unit scale (the two-decimal test fixture is non-normative);
- each asset's issuer account is proven to share its declared network;
- issuance eligibility holds for an active asset with an active issuer;
- issuance eligibility fails when the issuer account is frozen;
- issuance eligibility fails when the asset is not active (the draft-status case).

These tests do not select production RFT decimals, a production network identifier, or cross-network migration semantics.

## Registry-aware financial-machine regressions

The registry-aware tests compile the following cases:

- the active typed asset and active issuer pass the new issuance gate only after the existing principal/account-control and exact issue-grant policy passes;
- a draft asset is denied even when the underlying authority and control policy allows the issue;
- a frozen issuer is denied even when the underlying authority and control policy allows the issue;
- transfer and burn authorization predicates are definitionally unchanged by the adapter;
- one admitted typed issuance is a reachable transition of the new combined financial machine, and the resulting state retains holder/supply reconciliation, mapped subledger agreement, and aggregate signed-ledger conservation.

The gate is intentionally issuance-specific in this block. It does not yet formalize lifecycle transitions or impose asset/issuer activity checks on transfer or burn.

## Exact asset-denominated base-unit regressions

The `SIRMTests.lean` suite compiles these exact-conversion cases:

- whole-unit amounts convert by multiplying by the metadata scale `10 ^ decimals`;
- an input using exactly the asset's decimal precision maps its coefficient directly to base units;
- input with additional trailing zero digits is divided exactly and accepted;
- input with nonzero excess precision is rejected rather than truncated or rounded;
- a caller-supplied inclusive maximum is enforced by returning `Fin (maxBaseUnits + 1)` or `none` when out of range.

The range proof is parameterized by a natural-number maximum. It does not select a machine integer width or claim runtime overflow safety for a Rust implementation. Production decimals remain unselected.


## Exact cross-network migration arithmetic regressions

The `SIRMTests.lean` suite compiles synthetic-rate examples and generic theorems:

- a positive rational rate decomposes source-scaled units into target units times the denominator plus a strictly smaller residual numerator;
- a residual that cannot yet form one target base unit is retained;
- later source input consumes the carried residual and releases the exact accumulated target amount;
- the cumulative scaled-value equation remains invariant after every accrual;
- accumulator types are scoped to a rate and a partition, so different owners or rate configurations cannot silently share dust state;
- a route connects distinct assets on distinct registered networks, and route eligibility requires both assets and both issuer accounts to be active.

The rate values in regressions are synthetic. These proofs do not implement migration authorization, burning, minting, bridge settlement, replay protection, or production custody.


## Authorized atomic cross-network migration regressions

The `SIRMTests.lean` suite compiles a two-step synthetic migration through the verified migration machine:

- the source holder and destination recipient are pinned to the route's respective networks;
- the same principal must control the source holder and destination issuer and possess the exact burn and issue grants;
- the first source unit is burned while its fractional target residual is retained and no whole target unit is issued;
- the second source unit consumes the carried residual and issues exactly one target base unit;
- both holder balances and their corresponding source/destination GL subledgers change in the same state transition;
- the reachable-state theorem preserves holder reconciliation, mapped subledger agreement, aggregate GL balance per asset, and exact residual conservation.

The example uses a synthetic 2/3 base-unit rate. The residual is an auxiliary exact claim subledger, not a fractional posting to the integer GL. Replay/idempotency and external bridge execution remain out of scope.


## Exact fee-accounting regressions

The fee-accounting module and `SIRMTests.lean` compile theorem-level checks for:

- exact gross = net + fee decomposition in integer base units;
- zero-fee and full-fee boundary cases;
- rejection of a fee greater than gross;
- a generic proof that every admitted fee amount decomposes exactly;
- separate ordinary-transfer and fee-authorization witnesses;
- a funded net leg followed by a funded fee leg, with the fee collector credited explicitly;
- one combined balanced journal for the two legs;
- preservation of holder/supply reconciliation, mapped holder/GL agreement and aggregate signed GL totals through the verified fee machine.

These are abstract Lean transition proofs, not a production tariff, percentage calculation, tax treatment, revenue-recognition policy, runtime transaction processor or Rust implementation. The collector is a holder in this first model.


## Authorized escrow accounting regressions

The escrow regressions compile the authorized single-record deposit/release/cancel lifecycle, the financially integrated two-ID pooled-vault lifecycle, discrete expiry guards, and first-stage dispute intake/freeze. They check exact balances and GL postings, unchanged supply, aggregate pending liabilities, vault/GL/pool equality, reachable-state invariants, terminal-ID non-reuse, and the fact that a disputed ID cannot be released, voluntarily cancelled, or expired while another ID remains independent. Wall-clock binding, automatic scheduler liveness, dispute adjudication/evidence/outcome settlement, and external settlement finality remain open.

## Escrow expiry and time-lock regressions

The timed fixture assigns the two pending escrow IDs distinct absolute deadlines (10 and 5) over an abstract `Nat` clock. It opens both records before their deadlines, advances time monotonically to the second deadline, and proves that release and voluntary cancellation are no longer admissible for that ID. Expiry is a separate permissioned refund: it requires the dedicated `mayExpireEscrow` policy witness, returns the selected 25 units to the depositor, and marks that record `expired` rather than `cancelled`. The other 40-unit record remains pending; the reachable-state theorem proves the remaining vault-holder balance, mapped vault GL subledger and pooled pending liability all equal 40. A negative regression shows that the ordinary cancellation permission alone does not authorize expiry.

This is a discrete abstract-time safety specification. It does not bind `Nat` to a wall clock, prove an external scheduler will invoke expiry, persist deadline terms inside the escrow record, or prove runtime atomicity.


## Escrow dispute-freeze regressions

The dispute fixture raises an authorized claim against the pending 25-unit beta escrow before its deadline. It proves that the disputed ID cannot be released or voluntarily cancelled, advances the discrete clock to the deadline, and proves that timeout expiry remains blocked even though the deadline has elapsed. The 65 units backing both pending escrows remain in the vault, and the independent alpha ID is not marked disputed. The wrapper's reachable-state theorem continues to preserve the timed holder/supply, vault, pooled-liability and mapped-GL invariant. This is a permanent first-stage freeze: adjudication, evidence verification, appeals, outcome-specific settlement and external finality remain open.

## Canonical encoding checks (proposal v0)

Three independent checks use the same byte layout (`engineering/canonical_encoding/SPEC_v0.md`):

- Python reference: `python3 -I scripts/canonical_encoding_reference.py` regenerates `engineering/canonical_encoding/results/vectors_v0.json` and checks round trip, exhaustive small-domain injectivity (2268 requests), malformed-input rejection and byte-identical output.
- Lean: `SIRM.CanonicalEncoding`, `SIRM.CanonicalRequestEncoding` and `SIRM.CanonicalRequestLink` prove round trip and injectivity for in-range requests of a concrete bounded record; they are compiled by `lake build` in the Lean job.
- Rust: `cd rust/sirm-codec && cargo test` compares bytes and SHA-256 with the Python vectors and repeats the round-trip and rejection checks. The `Rust` job in the CI workflow also runs `cargo fmt --check`, `cargo clippy --all-targets --locked -- -D warnings` and `cargo test --locked` (codec, envelope, ledger, auth, machine, fee, escrow, time-lock, dispute, migration and registry-gate differential traces against committed Python references, each regenerable byte-identically with `python3 -I scripts/<name>_reference_trace.py`). `rust/sirm-codec/tests/machine_property.rs` adds a dependency-free seeded fuzz of the integrated processor (200 runs x 400 requests: fresh, replayed, conflicting, stale, future, out-of-range and extreme-amount requests) that checks conservation after every request, atomicity of every non-accepted outcome, nonce consecutiveness, replay fidelity and determinism of log replay; it is not a coverage-guided fuzzer and not a proof; the 17 static audit jobs are unchanged.

`SIRM.AuthenticatedStep` has three `decide` examples with a toy counter (authorized request processed, unknown principal and deprecated suite rejected without a state change).

`SIRM.ThresholdAuth` has four `decide` examples (2-of-3 accepted, repeated signature of one key rejected, a bad signature not counted, an index outside the policy not counted) and one theorem that shows one key registered twice counting twice (`duplicate_key_counts_twice`, the reason a policy must pass `KeysDistinct`), and `SIRM.RecoveryDelay` has five (too early, at the deadline, cancel by the current key, cancel by the recovery credential refused, classical successor refused).

`SIRM.KeyRegistry` has four `rfl`/`decide` examples (downgrade by rotation and by recovery rejected, a post-quantum rotation accepted, an unknown principal rejected) beside its general theorems.

`SIRM.SignatureSuite` has four concrete `decide` examples (accepted, deprecated-suite mismatch, unknown-suite mismatch, unknown principal) beside its general theorems about downgrade and substitution.

The signed request v1 proposal (`scripts/signed_request_v1_reference.py`, frozen vectors `signed_request_v1_vectors.json`) is checked with 10 valid vectors, 18 negative cases with expected reason codes (including downgrade, suite substitution, cross-suite signature reuse and stripped hybrid halves) and 13,792 single-byte mutations. ML-DSA signatures are randomized by OpenSSL, so the file is frozen and verified. It has no Rust or Lean counterpart and is not adopted.

The key lifecycle port (`rust/sirm-codec/src/keys.rs`, `tests/keys_trace.rs`, reference `scripts/key_registry_reference.py`, traces `key_registry_trace_v0.json`) is checked against the independent Python reference on 3,600 seeded operations (per-operation outcome, final state, unchanged state on rejection, legacy-key invariant after every step) and 1,500 k-of-n threshold cases, including duplicated signature lists. It is differential evidence, not a refinement proof.

The state commitment v1 proposal (`scripts/state_commitment_v1_reference.py`, vectors `state_commitment_v1_vectors.json`, `rust/sirm-codec/tests/commit_v1_conformance.rs`) checks that Python and Rust agree on the registry value encodings, both registry roots and the full root over the replayed processor trace, and that each of 18 single-field changes gives a distinct root. It is still a partial root, has no Lean statements and is not adopted.

The state commitment v2 proposal (`scripts/state_commitment_v2_reference.py`, vectors `state_commitment_v2_vectors.json`, `rust/sirm-codec/tests/commit_v2_conformance.rs`) adds the request-id cache, the authorization policy and the account/asset registry as ordered list hashes. Python and Rust agree on entry encodings, the three commitments and the full root over the replayed processor trace (2270 cache entries) and on the policy and registry commitments of 24 registry episodes; 12 single-component changes give distinct roots. Still a partial root (escrow, time-lock, dispute, migration, fees and governance are not covered), no inclusion proofs for these components, no Lean statements, not adopted.

The state commitment v3 proposal (`scripts/state_commitment_v3_reference.py`, vectors `state_commitment_v3_vectors.json`, `rust/sirm-codec/tests/commit_v3_conformance.rs`) adds the escrow, time-lock and dispute component. The Python reference regenerates the 1500 dispute episodes and checks them against the committed trace; Rust replays them and the 1500 per-episode commitments are byte-identical; 11 single-field changes give distinct commitments and the full root agrees. The escrow machine has its own holdings, separate from the processor's. Still partial (migration, fees, governance and thresholds are not covered), no inclusion proofs, no Lean statements, not adopted.

The state commitment v4 proposal (`scripts/state_commitment_v4_reference.py`, vectors `state_commitment_v4_vectors.json`, `rust/sirm-codec/tests/commit_v4_conformance.rs`) adds the asset-migration component. Python commits the final states recorded in the independent migration trace; Rust replays all 1505 episodes and the commitments are byte-identical; 12 single-field changes give distinct commitments and the full root agrees. Fees have no persistent state in this code and there is no governance module, so nothing further exists to commit. The machines keep separate ledgers; no inclusion proofs; no Lean statements; not adopted.

The state commitment proposal (`scripts/state_commitment_reference.py`, vectors `state_commitment_vectors_v0.json`, `rust/sirm-codec/tests/commit_conformance.rs`) is checked by two independent Python algorithms, proofs with tampering, byte-identical Rust roots, and the root of the replayed integrated processor trace. It covers balances, supply and nonces only, has no Lean statements and is not adopted.

The signed request layer proposal (`scripts/signed_request_reference.py`, vectors `signed_request_vectors_v0.json`, `rust/sirm-codec/tests/signed_conformance.rs`) is checked with an RFC 8032 vector, 8 vectors with byte-identical signatures from two Ed25519 implementations, rejection of every single-byte mutation, structured negatives and a node pipeline test. It has no Lean statements and is not adopted.

The receipt encoding proposal (`scripts/canonical_receipt_reference.py`, vectors `receipt_vectors_v0.json`, `rust/sirm-codec/tests/receipt_conformance.rs`) is checked the same way: 11 vectors, an exhaustive small-domain run of 4374 receipts, 12 malformed-input and 7 encoder rejections, and a link to the integrated processor. It has no Lean statements. These checks show agreement of three descriptions of one proposed layout. They do not adopt it as the protocol format, and the link to the polymorphic `FinancialTransactionRequest` (`SIRM.CanonicalRequestLink`) holds only for caller-supplied injective index maps whose images are in range; choosing and bounding the real numbering is open.

The integrated state machine reference (`scripts/integrated_machine_reference.py`, trace `engineering/ledger_core/results/integrated_trace_v0.json`, proposal step I1) puts transfer, issue, burn, escrow, time and migration on one ledger and one request pipeline. It is checked by reproducing the 4000-request old processor trace byte for byte, by invariants after every step (conservation, vault equals pending escrow, dust equation, filings imply records, rejected requests change nothing) over 402 episodes including two at the u128 boundary, and by deterministic regeneration. It is Python only: no Rust differential test, no Lean statements, and the rules for the new operations are proposals.

The Rust port of the integrated machine (`rust/sirm-codec/src/integrated.rs`, test `rust/sirm-codec/tests/integrated_trace.rs`, proposal step I2) replays the 402 episodes of the Python reference trace and compares every outcome token and the final state (balances, supply, nonces, clock, receipts, escrow records, filings, migration totals), checks the invariants after every step and that rejected requests change nothing, and replays the old 4000-request processor trace through the new machine. Differential evidence only; no encoding, commitment or Lean counterpart yet.

The request encoding v1 (`rust/sirm-codec/src/request_v1.rs`, test `rust/sirm-codec/tests/request_v1_conformance.rs`, reference `scripts/request_v1_reference.py`, step I3) is compared against 16 vectors and the aggregate digest over 27816 requests of the integrated trace, checked for canonical-only acceptance under single-bit mutations, and replayed bytes -> decode -> machine against all 402 reference episodes. Differential evidence, not a proof.

The state commitment v5 (`rust/sirm-codec/src/commit_v5.rs`, test `rust/sirm-codec/tests/commit_v5_conformance.rs`, reference `scripts/state_commitment_v5_reference.py`, step I4) commits the final state of the 402 integrated episodes; the Rust roots equal the independent Python roots (all distinct), the components of a rich example agree, and seventeen single-field changes give distinct roots in the reference. Differential evidence, not a proof.

`SIRM.IntegratedPipeline` has six `simp` examples with a toy counter machine (accepted, denied, future, replay, renamed replay is stale, same id with a different request is a conflict); its theorems depend on `propext` and `Quot.sound`, and 2 of them also on `Classical.choice` (axiom scan, `scripts/axiom_scan.sh`).

The signed request layer v2 (`rust/sirm-codec/src/signed_v2.rs`, test `rust/sirm-codec/tests/signed_v2_conformance.rs`, reference `scripts/signed_request_v2_reference.py`) is checked against 22 valid vectors and 26 negative cases from the Python reference: Ed25519 signatures are reproduced byte for byte and verified, post-quantum wires are refused with `VerifierUnavailable` after all structural checks, no single-byte mutation is accepted, and an end-to-end node lets only verified requests reach the integrated machine. The Python script verifies the frozen ML-DSA and hybrid vectors (14,062 mutations rejected).

`SIRM.IntegratedLedger` has a concrete scenario (issue, open an escrow, release it) with `decide` checks of the balances and an invariant proof along it, so the invariants are shown not to be vacuous; its theorems depend only on `propext` and `Quot.sound` (checked with `#print axioms`).

The `SIRM.IntegratedLedger` scenarios include a migration at rate 3/2 (5 source units give 7 target units and dust 1; `5 * 3 = 7 * 2 + 1` checked with `decide`) with an invariant proof along it.

The `SIRM.IntegratedLedger` scenarios include a dispute (after filing, release and expire are refused, the invariants still hold) and time (`advance` only forward), checked with `decide`.

The `SIRM.IntegratedLedger` authorization theorems (`no_debit_without_control`, `time_only_by_clock`, `filing_only_by_grant`, `mint_only_by_grant`) are universally quantified over policies and requests; they are proofs, not tests, and rely only on `propext` and `Quot.sound`.

`rust/sirm-codec/tests/integrated_ceiling.rs` re-implements the Lean predicate `fitsB` of the `u128` ceiling (`SIRM/BoundedAmounts.lean`, proposal) with checked arithmetic and compares it with `integrated::Machine` on 400 seeded runs pushing supply counters, migration totals and the carried remainder towards `u128::MAX` (28,708 accepted and 41,264 overflow-denied issues, 3,966 accepted and 12,364 overflow-denied migrations): the machine accepts exactly when the predicate holds, never denies for overflow what the predicate allows (so its extra balance checks are redundant on reachable states), a denial changes nothing, and the invariant holds after every request. It is differential evidence on those runs, not a refinement proof, and it covers only the conditions in the predicate. Writing it exposed that `Machine::invariant()` returned false on valid states whose migration products exceed `u128` (the equation `source * num = target * den + dust` was evaluated with checked `u128` products); it is now evaluated in exact 256-bit arithmetic (`mul_wide`, `add_wide`, with unit tests). Only tests call `invariant()`; no runtime path was affected.

The arbiter operation `resolve(id, to_beneficiary)` is part of the Rust machine (`integrated::Op::Resolve`, `Kind::Resolve`, denial cause `NotDisputed`, code `resolve:o`) and of the Python reference (`scripts/integrated_machine_reference.py`, drawn only when `episode(..., arbiter=True)`; the base trace `integrated_trace_v0.json` is byte-identical to before). Its own trace, `scripts/integrated_resolve_reference_trace.py` -> `engineering/ledger_core/results/integrated_resolve_trace_v0.json` (300 episodes, 127 accepted resolutions: 67 to the beneficiary, 60 to the depositor; denials `resolve:auth`, `resolve:w`, `resolve:n`, `resolve:o` and the frozen `release:x`, `cancel:x`, `expire:x`), is replayed outcome by outcome by `rust/sirm-codec/tests/integrated_resolve_trace.rs`, with the invariants after every step and unchanged state after every rejection. `resolve` has a wire encoding only in request encoding v2 (`rust/sirm-codec/src/request_v2.rs`, `tests/request_v2_conformance.rs`, reference `scripts/request_v2_reference.py`, `engineering/canonical_encoding/SPEC_request_v2.md`: tag 10, escrow id u32 and one flag byte 0 or 1, 62 bytes; v2 equals v1 except for the domain on tags 0 to 9). The Rust test reproduces the 19 vectors and the aggregate digests of both traces (27816 and 25137 requests, 3647 of them resolve) and replays both traces through bytes -> decode -> machine. `request_v1::encode` still returns `EncodeError::UnsupportedOperation` for resolve, request encoding v1 and its frozen vectors are unchanged. Signed request v3 (`rust/sirm-codec/src/signed_v3.rs`, `tests/signed_v3_conformance.rs`, reference `scripts/signed_request_v3_reference.py`, `engineering/canonical_encoding/SPEC_signed_request_v3.md`) carries request encoding v2: 26 valid vectors, 32 negative cases, 14,358 single-byte mutations rejected in Python, the Ed25519 signatures reproduced byte for byte in Rust, ML-DSA and hybrid wires refused with `VerifierUnavailable` as before, and an end-to-end node test in which a signed resolve settles a dispute, a replay is answered from the cache, and a second or ungranted resolve is denied. Signed requests v0 to v2 are unchanged and `state_root_v5` is `None` for a machine whose cache holds a resolve request (tested). State commitment v6 (`rust/sirm-codec/src/commit_v6.rs`, `tests/commit_v6_conformance.rs`, reference `scripts/state_commitment_v6_reference.py`, `engineering/canonical_encoding/SPEC_state_commitment_v6.md`) is v5 with new domains, cache entries in request encoding v2 and cause code 15: all 402 base roots and all 300 resolve-trace roots are byte-identical between the Python reference and the Rust machine (aggregate digests equal), the components of both examples agree, and every accepted or denied resolve request changes the root. The Lean pipeline now includes `resolve` as its eleventh operation (the Lean model and the Rust machine agree on its precondition and effect by construction of the test, not by proof). Differential evidence, not a refinement proof; proposal level.

## Lean replay of the Python traces

`replay/ReplayTraces.lean` replays `integrated_trace_v0.json` and `integrated_resolve_trace_v0.json` (52,953 requests) through the Lean pipeline and compares outcome class, authorization-denial reason and final core state; expected last line `LEAN_REPLAY requests=52953 mismatches=0`. Run: `lake env lean --run replay/ReplayTraces.lean engineering/ledger_core/results/integrated_trace_v0.json engineering/ledger_core/results/integrated_resolve_trace_v0.json`. It also runs in CI. Differential evidence over fixed traces, not a refinement proof; it found the self-transfer gap described in the development journal.


## Independent ARITHION financial arithmetic audit

The Rust assurance job checks out ARITHION v0.2.1 at the immutable commit `57f6454d4caecd32f795beae703561c881d8bdf8` and runs `scripts/arithion_finance_verify.py` after regenerating the committed Python reference traces.

The script creates closed Q-equality v0.2 proof objects for:

- every final migration episode, checking the exact cumulative source/target/dust equation and separately checking `dust < denominator`;
- every accepted fee operation, checking `net + fee = gross`;
- the selected founder-rate identity and the documented genesis allocation reconciliation.

Every certificate is checked by both the ARITHION primary proof-object loader and the independent Fraction-based verifier. Both must return an unconditional result with matching SHA-256 proof-object digests.

This is a concrete arithmetic cross-check of the committed trace values. It does not prove Rust-to-Lean refinement, general transaction correctness, inequalities in the ARITHION kernel, authorization, signatures, hashing, persistence, concurrency, or production security. Lean remains normative; Rust remains the reference execution implementation. Full scope and limitations: [ARITHION integration](ARITHION_INTEGRATION.md).

The ARITHION audit also checks the final snapshots of both integrated-machine
traces (52,953 requests across 702 episodes): for each asset, minted supply
equals burned plus outstanding supply, the holder balances sum to outstanding
supply, and the pending escrow liability equals the designated vault balance.
For each episode it checks the cumulative migration equation and separately
checks the residual bound. This adds 2,808 supply, 1,404 escrow-backing, and
702 integrated-migration certificates. The resulting audit contains 8,715
certificates, each accepted by both verifier paths. These are final-state
arithmetic checks; Lean replay and Rust differential tests remain responsible
for the per-request trace checks.


### ARITHION source-language execution

The CI audit compiles arithion/financial_core.ar through the pinned ARITHION
source compiler and executes its typed rational functions against committed
financial values. It checks supply and holder reconciliation, fee
decomposition, every accepted migration quotient/remainder step, genesis
allocation, and the integrated-machine escrow reserve equation. The runner
reports the number of typed source-language calls by formula.

These executions are separate from the closed Q-equality proof objects:
source execution uses the typed ARITHION evaluator; proof objects remain
checked by both proof-object verifier paths. The current source grammar has
no integer division, remainder, inequalities or u128 type, so those
conditions remain checked by the existing reference, Lean and Rust tests.
This is exact arithmetic cross-checking, not a production transaction
runtime or a universal proof of the Python compiler/evaluator.


### Operation-level ARITHION checks

The CI verifier replays every operation in the 3,000-entry holder-ledger trace
and the 4,000-entry fee trace. Each accepted debit/credit leg is evaluated by
the typed ARITHION source functions for local balance change, pair conservation
and signed journal balance. It also replays all 1,500 episodes of each
standalone escrow, time-lock and dispute corpus, checking final balances,
pending-vault backing, deadlines, phases and dispute filings. Eleven mutated
identities must be rejected by the typed evaluator.

These are finite checks of the committed reference corpora, not proofs of all
possible transactions. The signed journal check covers the movements present
in those traces; the generic Lean journal theorem remains separate from a
production journal-posting implementation.


Negative time is a deliberate rejection case, not malformed financial data.
The time-lock and dispute traces contain 49 attempted advances to -1, each
expected to return outcome `t`; the verifier parses the clock as signed while
keeping balances, supplies, deadlines and amounts non-negative.
