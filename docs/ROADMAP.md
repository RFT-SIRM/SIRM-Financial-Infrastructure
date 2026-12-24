# Roadmap and Completion Gates

**Verified baseline for this roadmap update:** `main` contains merge commit `82af287ff4d4747865a1fc760ce7c878faa81c36` (PR #141, 24 December 2026). The protected branch requires 20 checks: Lean, Rust, Refinement, and 17 static audits. PR #141 passed all 20 checks on its head before merge; the pinned ARITHION audit runs inside the Rust job.

**Status rule:** [x] means the stated scope exists in the repository in the documented form and passed its stated CI/test gate. It does not mean the work is a production implementation or an external service exists.

## Phase 0 — formal development foundation
- [x] Establish SIRM/RFT naming and repository boundaries.
- [x] Pin Lean and Mathlib; configure the SIRM library and theorem-level test driver.
- [x] Configure PR CI: one Lean job, one Rust job, one Refinement job, and 17 static-audit jobs; all 20 checks are required on main.
- [ ] Add a dedicated Lean linter driver.
- [x] Add deterministic reference-machine regression and adversarial property tests; persistent node-runtime and crash/recovery tests remain open until a durable runtime exists.

## Phase 1 — financial accounting kernel

### Formalized and CI-checked
- [x] Per-asset supply state, holder balances and holder/supply reconciliation.
- [x] Balanced per-asset journals, aggregate signed-ledger conservation and mapped subledger agreement under stated assumptions.
- [x] Guarded transfer, issuance and burn transitions in an abstract combined financial state.
- [x] Separate finite authority grants and principal/account-control relations.
- [x] Typed finite account/asset registries, lifecycle metadata and issuer/network coherence.
- [x] Exact decimal-to-integer base-unit conversion without floating point or nonzero precision truncation.
- [x] Exact rational cross-network conversion with rate- and partition-indexed residual carry-forward.
- [x] One abstract authorized migration pairing source burn, destination issuance, two balanced journals and residual update.
- [x] Migration-scoped per-principal sequential nonce: reject mismatches, advance the accepted nonce with migration state, and preserve other principals' nonces.
- [x] Reachable-state invariant theorems and theorem regressions wired into `lake test`.
- [x] Abstract typed transaction envelope: exact request-ID receipt replay, conflict rejection, nonce mismatch rejection, receipt consistency, and financial-invariant preservation in reachable states.
- [x] Abstract authorization-denial cache: cache only at the exact current nonce, do not consume nonce or change financial state, enforce one request-ID namespace across success/denial receipts, and replay the cached denial after a later nonce advance.
- [x] Abstract insufficient-funds denial cache for authorized non-self transfers and burns: cache only at the exact current nonce and an unused request ID, do not change balances/GL/nonce, and return the original insufficient-funds response on exact retry. Self-transfers and unauthorized requests are not classified as insufficient-funds failures; issuance has no debit-funding precondition.

- [x] Exact-base-unit fee transfer with separate transfer/fee authorization, a balanced combined journal, and holder/GL/supply conservation (tariff and non-holder revenue policy remain open).
- [x] One-record escrow open, release and cancellation with separate authorization, exact vault backing, and holder/GL/supply conservation.
- [x] Multiple concurrent escrow IDs, aggregate per-asset pending liabilities, and exact reconciliation to the designated vault-holder balance and mapped GL subledger.
- [x] Abstract escrow expiry/time locks: fixed per-ID deadlines, monotone discrete time, pre-deadline release/cancel guards, and a separately authorized post-deadline refund recorded as `expired`, preserving vault/GL/pool backing. Wall-clock binding and scheduler liveness remain open.

### Dispute lifecycle formalized
- [x] First-stage escrow dispute intake/freeze (PR #24). An authorized claimant can flag a pending escrow before its deadline; release, voluntary cancellation, and timeout expiry are then blocked for that ID while funds remain in the pooled vault.
- [x] Accounting-only dispute resolution: an explicit resolve grant selects payment to the beneficiary or depositor, consumes the filing, and pays the exact escrow amount from the vault once. This proves accounting behavior, not arbiter identity, evidence quality, fairness, or appeal rights.

### Still open
- [ ] Dispute adjudication policy, evidence validation/provenance, arbiter identity and qualification, criteria for selecting the beneficiary or depositor, appeals, and reversal policy.
- [ ] External settlement evidence and finality, including the policy for reconciling external delivery with the internal escrow state.
- [ ] Pending-pool and residual accounting beyond the migration-specific dust subledger.
- [ ] Redemption obligations, liability accounts, reserve assumptions and supply caps.
- [ ] Complete posting policy for custody, customer-liability and control accounts.
- [ ] Production transaction execution: adopt the current reference wire proposals, decide transaction expiry and signer/threshold policy, persist nonce/receipt storage, define deterministic event/error schemas, and specify concurrency, rollback, and crash recovery. The Rust integrated processor is an in-memory reference machine; it is not a durable production runtime. The Lean envelope covers successful receipts plus cached authorization and insufficient-funds denials, not every runtime failure class.
- [ ] Asset-collision, route-change and migration-failure policies.

## Phase 2 — protocol-level semantics
- [ ] Reconcile global field with individual account states.
- [ ] Prove distribution equivalence to account-level postings where required.
- [ ] Formalize negative-entropy semantics and debt safety.
- [ ] Define edge costs, network fees, governance and upgrade transitions.
- [ ] Verify that new operations compose without weakening existing invariants.

## Phase 3 — deterministic Rust reference implementation

### Implemented and checked
- [x] Integrated reference machine with eleven operations: transfer, issue, burn, escrow open/release/cancel/expire, dispute, time advance, migration, and resolve. The Rust implementation is checked against the independent Python reference; the committed base and resolution traces are also replayed through the Lean model in CI.
- [x] Reference wire formats and vectors: request encoding v2, signed request v3, and state commitment v6 cover the eleven-operation machine. Rust verifies Ed25519 signatures and rejects ML-DSA/hybrid suites as unavailable; these formats remain reference proposals, not a deployed or adopted network protocol.
- [x] Checked u128 arithmetic and deterministic rejection are used in the Rust reference machine. The separate Aeneas refinement package proves ten helper specifications for the extracted rust/sirm-keys-core functions; SIRM.BoundedAmounts models the u128 ceiling in Lean. This does not prove the whole Rust machine.
- [x] Differential evidence includes Python/Rust traces, Lean replay of 52,953 requests over 702 integrated episodes, and adversarial machine testing (180,000 requests in CI; a 9-million-request extended run is recorded). ARITHION v0.2.1 independently checks 8,715 exact arithmetic certificates from the committed corpora through two verifier paths.

### Still open
- [ ] Full Rust-to-Lean refinement: the integrated cache, authorization, validation, state writes, receipts, and bookkeeping are not covered by end-to-end refinement proofs; they remain covered by differential tests. The Aeneas translation itself is trusted.
- [ ] Extend the proved decision core to the 256-bit arithmetic used by the migration invariant check. In particular, mul_wide and its paired add_wide operation in integrated.rs are not yet in rust/sirm-keys-core or covered by the Aeneas specifications. The next narrow proof target is to establish that these two-word operations implement the corresponding natural-number product and sum.
- [ ] Define durable runtime semantics: persistent nonce/receipt storage, cache retention or rate limits, transaction expiry, concurrent execution, and crash recovery. The response cache is currently unbounded; no eviction policy is selected.
- [ ] Complete independent security and implementation review. The recorded November review is not an independent third-party audit.

## Phase 4 — RFT Network
- [ ] Specify deterministic execution, block format and state commitments.
- [ ] Build a single-node local development network before selecting multi-node consensus.
- [ ] Specify authenticated transport, peer discovery, node identity, validator admission and recovery.
- [ ] Analyze consensus safety/liveness, finality, censorship, equivocation and data availability.
- [ ] Run an adversarial multi-node testnet and exercise upgrades and recovery.

No consensus algorithm or production network is claimed as selected or deployed by the current financial foundation.

## Phase 5 — institutional infrastructure
- [ ] Specify treasury, custody, reserve evidence, settlement and reporting interfaces.
- [ ] Establish legal responsibilities and jurisdiction-specific compliance where applicable.
- [ ] Obtain independent custody, reserve, security, privacy and operational attestations.
- [ ] Keep external legal and asset claims separate from properties proved by Lean.

## Phase 6 — production release
No public token sale, customer deposits, real-money settlement or mainnet launch before the relevant legal, custody, reserve, security, implementation and operational gates are independently satisfied.

## Recommended execution order
1. Extend the Aeneas proof core to the wide multiplication/addition used by the integrated migration invariant; then continue expanding the Lean-to-Rust refinement boundary beyond the ten currently proved helper specifications.
2. Decide the remaining accounting policy: arbiter identity and evidence provenance, adjudication, appeals, reversal, external settlement finality, reserves, redemption, liability accounts, and complete custody/customer-liability postings. Resolve currently provides only a granted accounting transition; it does not decide a fair outcome.
3. Select a bounded response-cache retention/rate-limit policy and complete persisted nonce/receipt storage, transaction expiry, deterministic failure schemas, concurrency, rollback, and crash recovery. Do not introduce eviction before its replay semantics are specified.
4. Build a single-node development network only after the financial model, runtime semantics, and implementation evidence are sufficiently closed; only then design and test consensus.
5. Proceed to institutional pilots and production gates only after independent reviews.

A network cannot repair an incomplete accounting model, and consensus cannot establish the correctness of an underspecified financial transition.


Escrow formalization is layered: `EscrowAccounting` proves the single-record authorized lifecycle; `EscrowRegistry` adds concurrent, permanently allocated IDs; `EscrowPooledReserve` derives aggregate pending obligations by asset; `EscrowFinancialIntegration` proves those obligations equal the designated vault-holder balance and mapped GL subledger; `EscrowTimeLocks` adds discrete per-ID deadlines and timeout refunds; and `EscrowDisputes` adds a first-stage authorized dispute freeze. `IntegratedLedger.resolve` adds a grant-protected, accounting-only payout to the beneficiary or depositor. Arbiter identity, evidence verification, appeal and reversal policy, external settlement finality, and production persistence/idempotency remain open.
- [x] Integrated state machine: one shared Rust reference ledger and request pipeline cover eleven operations, with Python reference traces, a concrete Lean ledger model (SIRM/IntegratedLedger.lean), generic Lean request-pipeline theorems, the u128 bounds layer, and CI replay of the committed integrated traces through Lean. Request encoding v2, signed request v3, and state commitment v6 cover resolve. This is substantial model and differential evidence, not an end-to-end Rust-to-Lean refinement proof; the machine-wide refinement remains open.
- [ ] Post-quantum security architecture: a proposal exists (`docs/POST_QUANTUM_SECURITY_ARCHITECTURE.md`, `docs/PQ_DECISIONS_PROPOSED.md`), not adopted and not reviewed; no implementation. Phases P1 to P5 and their gates are listed there. P1 has started (Lean abstract models `SIRM/SignatureSuite.lean` and, for P2 key transitions, `SIRM/KeyRegistry.lean`, `SIRM/ThresholdAuth.lean` and `SIRM/RecoveryDelay.lean` and the generic `SIRM/AuthenticatedStep.lean` also exist; state commitment v1 adds the key and suite registries and a protocol header in Python and Rust, still a partial root; a Rust port of the key lifecycle, recovery delay and threshold models, checked differentially against Python, exists in `rust/sirm-codec/src/keys.rs`): signed request v1 (suite registry, ML-DSA-65, hybrid) is a Python-only proposal (`engineering/canonical_encoding/SPEC_signed_request_v1.md`). P3 evaluation recorded in `docs/PQ_RUST_LIBRARY_EVALUATION.md` (RustCrypto `ml-dsa` 0.1.2 and `aws-lc-rs` 1.19.0 both verify the frozen ML-DSA-65 vectors; verification only, no library chosen, no dependency added).
