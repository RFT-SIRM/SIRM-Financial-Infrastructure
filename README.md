<h1 align="center">SIRM Financial Infrastructure</h1>
<p align="center">
  <sub>FORMAL FINANCIAL STATE / EXACT ACCOUNTING / PROTOCOL ASSURANCE</sub>
</p>

<p align="center">
  <a href="docs/FORMALIZATION_STATUS.md"><img src="badges/01-sirm-protocol.svg" width="148" height="30" alt="SIRM financial protocol normative Lean 4 model"></a>&nbsp;&nbsp;
  <a href="SIRM/Accounting.lean"><img src="badges/02-double-entry-ledger.svg" width="148" height="30" alt="Double-entry accounting with per-asset balanced journals"></a>&nbsp;&nbsp;
  <a href="SIRM/HolderAccountingBridge.lean"><img src="badges/03-supply-reconciliation.svg" width="148" height="30" alt="Holder and general-ledger subledger reconciliation with outstanding supply"></a>&nbsp;&nbsp;
  <a href="SIRM/AccountControl.lean"><img src="badges/04-dual-authorization.svg" width="148" height="30" alt="Separate account control and exact operation grant required for authorization"></a>&nbsp;&nbsp;
  <a href="SIRM/AssetUnits.lean"><img src="badges/05-typed-asset-model.svg" width="148" height="30" alt="Finite typed account and asset registries with exact integer base units"></a>
</p>

<p align="center">
  <a href="docs/TOKENOMICS.md"><img src="badges/06-genesis-policy.svg" width="148" height="30" alt="One-time selected genesis founder allocation policy rate of 1.309 percent"></a>&nbsp;&nbsp;
  <a href="SIRM/AuthorizedAssetMigration.lean"><img src="badges/07-atomic-migration.svg" width="148" height="30" alt="Authorized atomic cross-network migration using rational rates and carried residuals"></a>&nbsp;&nbsp;
  <a href="SIRM/FinancialTransactionEnvelope.lean"><img src="badges/08-replay-protection.svg" width="148" height="30" alt="Global per-principal nonce and typed transaction receipts with exact retry handling"></a>&nbsp;&nbsp;
  <a href="docs/FORMALIZATION_STATUS.md"><img src="badges/09-escrow-disputes.svg" width="148" height="30" alt="Integrated escrow vault, time-lock and first-stage dispute freeze formalization"></a>&nbsp;&nbsp;
  <a href="LICENSE"><img src="badges/10-business-source-license.svg" width="148" height="30" alt="Business Source License 1.1 with change date 2030-11-23"></a>
</p>

**The normative financial-state and accounting specification for SIRM Protocol, formalized in Lean 4.**

SIRM Financial Infrastructure defines financial state, admissible operations, accounting relationships, and safety invariants. The Lean development is the source of truth for the protocol's mathematical semantics. A deterministic Rust reference implementation of the ledger machine and the signed wire layer exists and is tested (see the build report below); the independent RFT Network is a planned downstream stage and is not represented as built.

Build report, one page: which floors stand, what holds each one up and what was run to check it: [docs/STATUS_AT_A_GLANCE.md](docs/STATUS_AT_A_GLANCE.md); the review of 25 November 2026 with its numbers: [docs/REVIEW_2026-11-25.md](docs/REVIEW_2026-11-25.md).

## 1. Where this project fits

[UltraCore-RFT](https://github.com/RFT-SIRM/UltraCore-RFT) is the wider **RFT-SIRM research and engineering hub**. This repository is the dedicated financial-infrastructure workstream within that ecosystem: it owns the SIRM financial model, its Lean definitions, and the record of what has and has not been proved.

**RFT** means *Resonant Field Theory*. **SIRM** means *Synthetic Intelligence Reasoning Model*. Within this workstream, **SIRM Protocol** is the normative financial state-transition specification; **RFT Network** is the planned independent execution and settlement network; **RFT** is the planned native network asset.

The hub link is a project-navigation and research-lineage relationship. It does not imply a separate legal entity, corporate subsidiary, partnership, institutional endorsement, or deployed financial network. Older Rift repositories are historical prototype sources, not automatic authorities for the new protocol; see [Migration from Rift](docs/MIGRATION_FROM_RIFT.md).

## 2. A Note on Origin and Purpose

This project does not ask to be judged by the status, reputation, or promises of its author. It asks to be examined through its foundations: where its ideas come from, what principles guide its development, what has been formally established, and what remains to be proven.

SIRM Financial Infrastructure is one workstream within the RFT-SIRM research and engineering programme. Its purpose is to develop a rigorous financial foundation in which rules are explicit, accounting is coherent, authority is constrained, and critical state transitions can be examined mathematically.

The direction is deliberate: define before implementing; prove before claiming; preserve evidence and document assumptions; distinguish mathematical results from engineering, institutional, and legal claims; and make every major step open to independent examination.

The plan is public. The decisions are documented. The results are subject to verification.

The ambition is long-term, but progress must remain measurable. No destination is treated as achieved merely because it has been announced.

**Judge the work by its foundations, its evidence, and the path it is prepared to make visible.**

## 3. What We Are Building — Eight Layers

The cards below are a visual guide to the formal Lean foundation. Each illustration is an independent, repository-local SVG asset, so it can be rendered and reviewed separately.

<table>
<tr>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/financial-state.svg" width="88" height="88" alt="Ledger and accounting scales"/></p>
<strong>1. Financial State &amp; Accounting</strong><br/>
Balances, supply reconciliation, balanced journals and aggregate ledger conservation.
</td>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/authority-control.svg" width="88" height="88" alt="Shield and key"/></p>
<strong>2. Authority &amp; Account Control</strong><br/>
Operation grants and principal/account control are separate requirements.
</td>
</tr>
<tr>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/registries-assets.svg" width="88" height="88" alt="Typed registries database"/></p>
<strong>3. Typed Registries &amp; Assets</strong><br/>
Finite account and asset registries carry lifecycle, issuer, precision and network metadata.
</td>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/precise-units.svg" width="88" height="88" alt="Exact arithmetic calculator"/></p>
<strong>4. Exact Asset Units</strong><br/>
Integer base-unit conversion avoids floating point and silent nonzero rounding.
</td>
</tr>
<tr>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/cross-network-math.svg" width="88" height="88" alt="Connected network units"/></p>
<strong>5. Cross-Network Mathematics</strong><br/>
Exact rational conversion carries residuals in rate- and partition-scoped accumulators.
</td>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/atomic-migration.svg" width="88" height="88" alt="Paired migration arrows"/></p>
<strong>6. Authorized Atomic Migration</strong><br/>
One abstract transition pairs source burn, destination issuance, both journals and residual update.
</td>
</tr>
<tr>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/replay-protection.svg" width="88" height="88" alt="Replay protection shield"/></p>
<strong>7. Global Financial Replay Protection</strong><br/>
Transfer, issuance and burn share one expected nonce per principal; typed request IDs bind exact retries to cached responses.
</td>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/formal-verification.svg" width="88" height="88" alt="Formal proof and independent audit checklist"/></p>
<strong>8. Formal Verification &amp; PR Assurance</strong><br/>
Lean builds the normative model; Rust is checked against reference traces; ARITHION independently verifies selected exact financial equalities in CI, alongside 17 static audits.
</td>
</tr>
</table>

See [ARITHION integration and its trust boundary](docs/ARITHION_INTEGRATION.md) for the pinned independent arithmetic audit.

**Current boundary:** these cards describe the formal Lean model and its theorem regressions, not a deployed production service. The Rust reference implementation, production transaction processor, independent RFT Network, custody, reserves and institutional services remain future work with separate evidence gates.

## 4. Mission and development principle

Financial infrastructure needs explicit state and accounting rules, not only application code or operational promises. The project follows this order:

1. define the financial state and admissible transitions;
2. state the accounting and safety invariants;
3. prove transition preservation and reachable-state properties in Lean 4;
4. compile concrete theorem-level regression scenarios;
5. develop a separate deterministic Rust reference implementation;
6. establish and document its refinement/conformance relationship to Lean;
7. address network, security, institutional, and legal requirements through separate release gates.

A theorem applies only to its formal statement and assumptions. A green Lean build does not by itself certify a Rust executable, network, custodian, reserve, legal entity, or production financial service.

## 5. What the Lean model currently covers

The source is organized by responsibility rather than a wide module table.

### Financial state and supply

- `SIRM.FinancialCore` defines the supply state, initial state, issuance and burn transitions, and the one-time founder-allocation arithmetic.
- `SIRM.Holdings` defines nonnegative holder balances indexed by account and asset, with per-asset reconciliation to outstanding supply, funded transfers, issuance, and holder-bounded burns.

### General ledger and holder reconciliation

- `SIRM.Accounting` defines signed per-asset journal entries and conservation for balanced postings.
- `SIRM.HolderAccountingBridge` supplies matching journals for holder transfers, issuance, and burns, with pointwise subledger-agreement preservation under an unmapped-counterpart-account assumption.
- Holder balances and the signed general ledger are distinct projections. They are related by explicit posting rules; they must not be added together as if they measured the same quantity.

### Authorization and reachable-state safety

- `SIRM.Authorization` provides abstract, state-dependent authorization predicates and guarded transfer, issue, and burn operations. Issuance authorization explicitly distinguishes the issuer account from the recipient.
- `SIRM.AuthorityRegistry` stores finite static grants binding a principal, exact operation scope, asset, and maximum amount. An issue grant binds both issuer and recipient.
- `SIRM.AccountControl` defines a separate finite principal/account control relation. The combined policy requires control of the transfer source, issue issuer, or burn holder, as well as the exact operation grant. The recipient need not be controlled by the issuing principal when the grant explicitly authorizes that recipient.
- `SIRM.TypedRegistry` defines distinct finite account and asset identifier types, total metadata registries, account classes and lifecycle statuses, and asset decimal precision, issuer, status, and network metadata. The asset registry carries a proof that each issuer is on the asset's declared network.
- `SIRM.AssetUnits` converts explicit nonnegative decimal coefficients into integer asset base units without floating point or rounding. Excess decimal precision is accepted only when the excess digits are zero; a separate `Fin`-bounded adapter enforces a caller-supplied maximum without selecting a production machine width.
- `SIRM.AssetMigration` models explicit cross-network routes and positive rational base-unit rates. Quotient/remainder conversion is exact; residual dust is carried in a rate- and partition-indexed accumulator, never silently discarded or pooled across partitions. This is arithmetic and route eligibility, not a complete bridge transaction.
- `SIRM.AuthorizedAssetMigration` defines one proof-carrying transition that atomically burns source units, issues the target amount released by route-specific dust, posts both balanced holder/GL journals, and preserves the combined financial invariant. The dust claim subledger is scoped to one route, source holder, and recipient.
- `SIRM.ReplayProtectedAssetMigration` wraps that transition in a per-principal sequential nonce gate: only the exact next nonce is accepted, and the nonce advances in the same abstract state as the migration.
- `SIRM.ReplayProtectedFinancialMachine` extends the same sequential nonce policy across transfer, issue, and burn in one abstract financial state update.
- `SIRM.FinancialTransactionEnvelope` binds a typed operation payload and request ID to a stored response: exact retries are state no-ops, request-ID conflicts and nonce mismatches cannot be admitted as successful new requests, and the reachable-state invariant includes receipt consistency.
- `SIRM.FinancialTransactionDenials` adds a shared request-ID namespace for cached authorization and insufficient-funds denials. Both are admitted only at the exact current nonce, change neither balances nor GL nor nonce, and replay the original response on exact retry. Insufficient funds is distinct from authorization failure and applies only to authorized non-self transfers and burns.
- `SIRM.RegistryAwareFinancialMachine` composes the existing authority-grant and account-control policy with typed-asset issuance eligibility. Issuance requires an active asset and active issuer; transfer and burn authorization predicates remain unchanged. The adapter reuses the combined financial conservation theorem.
- `SIRM.StateMachine` proves a generic reachable-state invariant from initial-state and transition-preservation obligations.
- `SIRM.AuthorizedStateMachine` applies this pattern to authorization-gated holder transitions.

### Integrated financial transition

- `SIRM.AuthorizedFinancialMachine` combines holder balances and the signed general ledger in one abstract financial state. Its authorized transfer, issuance, and burn steps update both projections together.
- `SIRM.EscrowAccounting` defines the separately authorized single-record deposit/release/cancel primitive. `SIRM.EscrowRegistry` supports concurrent IDs; `SIRM.EscrowPooledReserve` derives aggregate pending liabilities by asset; and `SIRM.EscrowFinancialIntegration` ties those liabilities directly to the designated vault-holder balance and mapped GL subledger in one abstract transition.
- `SIRM.EscrowTimeLocks` adds a discrete monotone clock, immutable per-ID deadlines, pre-deadline release/voluntary-cancel guards, and a separately authorized post-deadline refund that records the distinct `expired` terminal phase. Its reachable-state theorem reuses the integrated holder/GL/pool invariant. It does not prove wall-clock binding or scheduler liveness.
- `SIRM.EscrowDisputes` adds authorized dispute intake for a pending escrow before its deadline. A filed dispute freezes release, voluntary cancellation, and timeout expiry for that ID while preserving the existing timed vault/GL/pool invariant; other IDs and clock advancement remain independent. This first stage is a permanent safety freeze, not adjudication or external settlement finality.
- `SIRM.CanonicalEncoding` and `SIRM.CanonicalRequestEncoding` formalize the proposed v0 canonical request encoding: a fixed-width big-endian codec and a concrete bounded request record, with proofs of value recovery, digit bounds, round trip (`decode_encode`) and injectivity for in-range requests. `SIRM.CanonicalRequestLink` links the record to the polymorphic `FinancialTransactionRequest`: through caller-supplied injective index maps, two in-range requests with the same request ID and equal encodings are equal (the concrete numbering and its range bounds are not constructed). This is a proposal, not an adopted protocol format. See [the v0 specification](engineering/canonical_encoding/SPEC_v0.md).
- `SIRM.IntegratedPipeline` and `SIRM.IntegratedLedger` model the integrated state machine proposal (step I5). `SIRM.IntegratedPipeline` is one generic request pipeline: request-ID lookup (replay or conflict), then nonce check, then authorization (deny by default), then domain validation, then one atomic apply with the nonce advance and a cached receipt. `SIRM.IntegratedLedger` instantiates it with a concrete shared ledger and all eleven operations (transfer, issue, burn, escrow open, release, cancel, expire, dispute, advance, migrate, resolve). For every request, for any authorization function and any validation that implies the ledger preconditions, it proves: conservation (`minted = burned + sum of balances` per asset), exact vault backing, the migration equation (`total source * num = total target * den + dust`, `dust < den`), frozen disputed escrows, a clock that never goes backwards, and filings that are removed only by `resolve`. A separate `Policy` model, mirroring the Rust `authorized` function, proves that an empty policy changes nothing, that a request cannot lower a balance its sender does not control, that time moves only under a clock grant, that a filing appears only under a dispute grant, and that supply grows only under an issue grant with a cap or through the migration stream. The file has 69 theorems, depends only on `propext` and `Quot.sound`, uses no Mathlib, `sorry` or `native_decide`, and is a model: amounts are natural numbers (the `u128` overflow denials are not modelled) and nothing here proves that the Rust code refines it. The balance conditions of burn and transfer are stated in the form of the Rust core decision `sub_ok` (`subOk`, `pre_burn_iff_subOk`, `pre_transfer_iff_subOk`); that matches the conditions, not the code. See [the proposal](docs/INTEGRATED_STATE_MACHINE_PROPOSAL.md). `SIRM.BoundedAmounts` adds the `u128` ceiling to this model as one more validation step (`boundVal`: a request whose effect would push a supply counter, a migration total or the migration amount past the ceiling is denied and changes nothing). Proved for any authorization and any validation that implies the preconditions: the ledger invariants still hold, and in every reachable state every supply counter, burned total, account balance, migration total and the carried remainder is at most `2^128 - 1` (balances and burned totals follow from conservation, so no separate balance check is needed for the bound). 19 theorems, only `propext` and `Quot.sound`, no Mathlib. For an issuance the ceiling check is stated in the form of the Rust core decision `add_ok` (`addOk`, `fitsB_issue_iff_addOk`, `addOk_none_iff_u128`, `boundVal_issue_overflow`); that matches the condition, not the code. The clock and the ids stay unbounded naturals, and nothing else proves that the Rust or Python code checks exactly these conditions (differential evidence only). `SIRM.DisputeResolution` adds the smallest exit from a frozen dispute as a separate layer (proposal; the same operation is now also the eleventh operation `resolve` of the Lean pipeline, see below; carried by request v2, state commitment v6 and signed request v3): `resolve` pays the escrow to the beneficiary or the depositor and consumes the filing, and `resolveStep` acts only with an explicit arbiter permission, on a pending escrow that has a filing. Proved (11 theorems, only `propext` and `Quot.sound`, no Mathlib): the ledger invariants are preserved, supply counters, migration totals and the clock are unchanged, the bounds of `SIRM.BoundedAmounts` are preserved, the payout is exactly the escrowed amount out of the vault, and an escrow cannot be resolved without the grant, without a filing, or twice. Who the arbiter is, evidence, deadlines, appeals and reversal stay open, and nothing claims a resolution is fair, only that it is accounted for. `resolve id toBen` is also an operation of `SIRM.IntegratedLedger` itself (precondition: the escrow is pending and has a filing; effect: the filing is consumed and the vault pays the beneficiary or the depositor), authorized by the explicit grant `ids p .resolve id`; all earlier invariants, the clock monotonicity, the bounds of `SIRM.BoundedAmounts` and the policy theorems were re-proved with it, and a new theorem `filing_removed_only_by_resolve_grant` states that a filing disappears only through a resolve by a principal holding that grant (`pipeline_files_stable` now excludes only a resolve of the same escrow). It matches the Rust and Python machines; its wire encoding is proposed in request v2, state commitment v6 and signed request v3.
- The integrated escrow invariant preserves holder/supply reconciliation, mapped subledger agreement, aggregate signed-ledger balance, and exact per-asset vault backing across all reachable multi-record states, including expiry refunds.
- `SIRMTests.lean` contains concrete theorem-level regression scenarios, including an integrated transfer → issuance → burn trace.

For theorem-by-theorem status, explicit assumptions, and remaining obligations, see [Formalization Status](docs/FORMALIZATION_STATUS.md) and [Mathematical Scope](docs/MATHEMATICAL_SCOPE.md).

## 6. Genesis allocation policy

> **SELECTED ONE-TIME GENESIS INPUT**
>
> **Founder rate: 1.309% · 13,090 ppm**
>
> Let `G` be the total genesis supply in the smallest integer accounting unit.
>
> **Founder allocation:** `A(G) = floor((13,090 × G) / 1,000,000)`
>
> **Remainder:** `U(G) = G − A(G)`
>
> The division is rounded down to a whole base unit, matching natural-number division in Lean. The remainder stays explicitly unallocated; it is not silently assigned to the treasury or another pool.

The Lean model states the exact rate and proves:

- `founderAllocation(G) ≤ G`;
- `founderAllocation(G) + remainingGenesisPool(G) = G`.

For example, if `G = 1,000,000,000,000` base units, the founder allocation is `13,090,000,000` base units. This is an arithmetic example, not a decision about total supply or token decimals.

The 1.309% rate is an adopted one-time policy input, not a theorem of economic optimality. It grants no automatic right to future issuance, fees, treasury assets, reserves, validator rewards, governance control, or protocol administration. Other genesis pools, the total supply, decimals, receiving address, custody, and vesting remain separate decisions. See [Tokenomics](docs/TOKENOMICS.md) and the [Constants Register](docs/CONSTANTS_REGISTER.md).

## 7. Why Lean 4

Lean 4 provides a formal language and a small trusted kernel for checking proof terms. Here it is used to express financial state, guarded transitions, arithmetic preconditions, journal balance, reconciliation, authorization predicates, and invariants over reachable states.

Formal proof does not remove the need to review the model. A proof may be correct while the modeled account universe is incomplete, an assumption is too strong, or correspondence to a future implementation has not yet been established. The project therefore keeps present declarations, assumptions, and open obligations visible.

## 8. Target architecture: Lean → Rust → RFT Network

<table>
<tr>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/formal-verification.svg" width="88" height="88" alt="Lean 4 normative specification and proof checks"/></p>
<strong>1. SIRM Protocol — Lean 4</strong><br/>
<sub><strong>Current · normative specification</strong></sub><br/>
Formal financial-state and transition model, checked through Lean builds and theorem-level regressions.
</td>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/rust-reference.svg" width="88" height="88" alt="Deterministic Rust reference implementation, in progress"/></p>
<strong>2. Rust Reference Implementation</strong><br/>
<sub><strong>In progress · deterministic execution</strong></sub><br/>
A separate implementation of the specified transitions, with its own refinement and conformance evidence. Holdings-level ports with differential tests exist; refinement to Lean is established only for a small decision core (`rust/sirm-keys-core`, see [refinement/README.md](refinement/README.md)), not for the rest.
</td>
</tr>
<tr>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/rft-network.svg" width="88" height="88" alt="Future independent RFT network"/></p>
<strong>3. Independent RFT Network</strong><br/>
<sub><strong>Future · network and settlement</strong></sub><br/>
Independent nodes, consensus, data availability and settlement require separate specifications and evidence.
</td>
<td width="50%" valign="top">
<p align="center"><img src="docs/assets/overview/institutional-applications.svg" width="88" height="88" alt="Future institutional applications and integrations"/></p>
<strong>4. Institutional Applications</strong><br/>
<sub><strong>Future · external integrations</strong></sub><br/>
Adapters and institutional services require independent security, custody, reserve, legal and operational gates.
</td>
</tr>
</table>

The Rust implementation is intended to be a separate implementation of the specified transition semantics. It is **not** produced by translating Lean source, and passing tests alone will not make it authoritative. Its workstream must include canonical serialization, checked arithmetic, deterministic failure behavior, differential/property tests, and a documented refinement/conformance argument.

The RFT Network is a later, independent stage. No consensus algorithm is selected in this foundation. Node identity, validator lifecycle, consensus safety and liveness, data availability, recovery, and network security require their own specifications and evidence. Institutional applications remain a further layer; they cannot turn external custody, reserves, or legal claims into Lean-proved facts.

## 9. Verification and current test scope

The repository's pinned workflow exposes 20 independent job checks on each pull request: one Lean job runs the normative build, the theorem-level test driver and an axiom scan of every theorem of the package, one Rust job runs the format, lint and differential tests of `rust/sirm-codec` and the unit tests of `rust/sirm-keys-core`, one Refinement job builds the separate `refinement/lean` package (the Aeneas translation of that Rust decision core and its proofs) and checks that no proof placeholder remains and that each refinement theorem depends only on the standard axioms, while 17 lightweight static audits independently check authorization boundaries, account control, integration, toolchain pins, and documentation. The Lean build is not repeated by the static jobs. All 20 checks are required status checks of the `main` branch. The theorem suite covers single-use and pooled escrow accounting, discrete per-ID expiry guards and timeout refunds, and first-stage per-ID dispute intake/freeze. Wall-clock sources, automatic expiry scheduling, dispute adjudication, evidence validation, appeals, outcome-specific settlement and external settlement finality remain open.


```bash
lake build
lake test
```

See [Lean CI](.github/workflows/lean.yml) and [Testing and Verification](docs/TESTING.md). The test driver compiles concrete theorem scenarios in `SIRMTests.lean`; it is not a randomized node test, runtime fuzzing campaign, or network test. Linting remains disabled until a dedicated lint driver is configured.

The Rust crate `rust/sirm-codec` is checked by the `Rust` CI job (`cargo fmt --check`, `cargo clippy --all-targets --locked -- -D warnings`, `cargo test --locked`; the unit tests of `rust/sirm-keys-core` run in the same job). It contains the request codec (shared vectors in `engineering/canonical_encoding/results/vectors_v0.json`) and holdings-level ports of the envelope idempotency policy, the ledger core, static authorization and account control, the integrated transaction processor, fee accounting, single-use escrow, pooled time-locked escrow, first-stage dispute freeze, asset migration, and the typed account/asset registry with the registry-aware issuance gate. Each port is compared against an independent Python reference trace committed under `engineering/`. The integrated machine (`integrated::Machine`, all eleven operations behind one request pipeline) has its own proposed wire formats, each with a Python reference, frozen vectors and Rust conformance tests: [request v1](engineering/canonical_encoding/SPEC_request_v1.md), [state commitment v5](engineering/canonical_encoding/SPEC_state_commitment_v5.md) (a root over accounts, assets, balances, supply, nonces, configuration, request cache and escrows) and [signed request v2](engineering/canonical_encoding/SPEC_signed_request_v2.md) (chain id and signature suite; the Rust verifier accepts only Ed25519, strictly, and reports ML-DSA and hybrid suites as unavailable rather than accepting them). `resolve` is carried from request v2, state commitment v6 and signed request v3 on (see the documentation map). These are differential tests of a separate implementation, not a refinement proof of the whole; Lean `Nat` is unbounded while Rust uses checked `u128` and rejects an overflowing step without writes. The one exception is a small loop-only decision core, `rust/sirm-keys-core`, which `sirm_codec` calls for the key checks, the nonce decision, the migration arithmetic and the checked `u128` sums, differences and nonce successors: ten specifications are proved for its Aeneas translation in the separate package `refinement/lean` (see [refinement/README.md](refinement/README.md)), built in its own CI job, with only the axioms `propext`, `Classical.choice` and `Quot.sound`. The Lean model states the nonce-ceiling, supply-ceiling and balance conditions in the same form (`succOk`, `addOk`, `subOk`); the two packages are on different Lean versions, so that link is by identical conditions, not by an imported theorem. The `u128` ceiling is added to the Lean model in `SIRM.BoundedAmounts` and compared with the Rust machine by `rust/sirm-codec/tests/integrated_ceiling.rs`, as differential evidence. The network-distinctness proofs of asset migration, wall-clock and scheduling, and network/consensus layers are not ported.

A passing build is evidence about the exact source revision and pinned toolchain. It is not evidence that the future Rust implementation, consensus protocol, production system, or institutional operations have passed their separate gates.

## 10. What remains outside the current proofs

The current declarations do **not** yet establish:

- a complete canonical asset registry or a production account universe;
- legal ownership of accounts or a concrete principal-to-account mapping;
- cryptographic signatures, key custody, signer thresholds, or production permission administration;
- a complete genesis assignment to founder, treasury, validators, ecosystem, community, and other real accounts;
- the production execution envelope: canonical bytes and hashing (a v0 request-encoding proposal has Lean round-trip proofs; the v1 request, v5 state-commitment and v2 signed-request proposals exist in Python and Rust only; none is adopted), signer/threshold rules, post-quantum signatures (a proposed suite registry and library evaluation exist in [the PQ architecture](docs/POST_QUANTUM_SECURITY_ARCHITECTURE.md), but no post-quantum verifier is implemented or accepted), expiry, fees, events, deterministic error schemas, persisted idempotent responses, rollback/recovery, and a concrete runtime refinement. The Lean model has an abstract global financial nonce, typed request-ID success receipts, and cached authorization/insufficient-funds denials, but does not prove a database/runtime implementation;
- production runtime atomicity or Rust/Lean refinement;
- reserve backing, solvency, redemption, or external asset existence;
- governance, validator-set changes, consensus safety/finality, censorship resistance, or data availability;
- privacy guarantees, legal enforceability, or regulatory compliance;
- independent cryptographic or security review: none has been performed. Every cryptographic format and parameter in this repository is a proposal written and checked by the project itself, and this is the main open risk.

The combined Lean financial machine does model holder and journal updates in one abstract transition. That is a mathematical state-transition result, not a claim that a production transaction processor, serialization format, signature system, or runtime has been implemented.

The staged requirements are recorded in [Release Gates](docs/RELEASE_GATES.md). Passing one gate does not imply that a later gate has passed.

## 11. Documentation map

### Protocol and financial model

- [Protocol Specification](docs/PROTOCOL_SPEC.md) — normative transition and determinism requirements.
- [Architecture](docs/ARCHITECTURE.md) — Lean, Rust, network, and application boundaries.
- [Accounting Model](docs/ACCOUNTING_MODEL.md) — holder balances and signed-ledger projections.
- `SIRM.FeeAccounting` — exact gross/net/fee decomposition, separately authorized fee transfers, balanced three-role holder/GL posting, and preservation of holder/supply and aggregate-ledger invariants. The fee collector is explicitly a holder in this initial model; tariff policy and non-holder revenue-account classification remain open.
- [Tokenomics](docs/TOKENOMICS.md) — founder genesis policy and unresolved supply decisions.
- [Constants Register](docs/CONSTANTS_REGISTER.md) — adopted, superseded, and unselected parameters.
- [RFT Network](docs/RFT_NETWORK.md) — intended independent network scope.

### Formal evidence and delivery status

- [Formalization Status](docs/FORMALIZATION_STATUS.md) — present Lean declarations and open proof obligations.
- [Mathematical Scope](docs/MATHEMATICAL_SCOPE.md) — precise theorem scope, assumptions, and limits.
- [Review of 25 November 2026](docs/REVIEW_2026-11-25.md) — what was run and read, with numbers, the findings and what was not covered.
- [Refinement of the Rust decision core](refinement/README.md) — ten specifications proved for the Aeneas translation of `rust/sirm-keys-core`, their limits and how to rebuild them.
- [Canonical encoding v0](engineering/canonical_encoding/SPEC_v0.md) — proposed request byte layout, checked properties and explicit gaps.
- [Integrated state machine proposal](docs/INTEGRATED_STATE_MACHINE_PROPOSAL.md) — one shared ledger and request pipeline for all ten operations, with the Lean slice and its proved invariants.
- [Request v1](engineering/canonical_encoding/SPEC_request_v1.md), [request v2](engineering/canonical_encoding/SPEC_request_v2.md) (v1 plus the arbiter operation `resolve`), [signed request v3](engineering/canonical_encoding/SPEC_signed_request_v3.md) (carries request v2), [state commitment v6](engineering/canonical_encoding/SPEC_state_commitment_v6.md) (v5 plus `resolve`), [state commitment v5](engineering/canonical_encoding/SPEC_state_commitment_v5.md) and [signed request v2](engineering/canonical_encoding/SPEC_signed_request_v2.md) — proposed wire formats of the integrated machine, with frozen vectors.
- [Development Journal](docs/DEVELOPMENT_JOURNAL.md) — dated record of every step, including dead ends.
- [Testing](docs/TESTING.md) — pinned build and theorem-level regression scope, including exact fee arithmetic.
- [Release Gates](docs/RELEASE_GATES.md) — staged proof, implementation, network, and production gates.
- [Roadmap](docs/ROADMAP.md) — development phases and incomplete work.
- [Session Workflow](docs/SESSION_WORKFLOW.md) — mandatory handoff, Lean debugging, and verification protocol for future sessions.

### Governance, security, and operation

- [Governance](docs/GOVERNANCE.md) — decision authority and change control.
- [Security Model](docs/SECURITY_MODEL.md) — authorization, threats, and security assumptions.
- [Post-quantum security architecture](docs/POST_QUANTUM_SECURITY_ARCHITECTURE.md), [proposed PQ decisions](docs/PQ_DECISIONS_PROPOSED.md) and [Rust PQ library evaluation](docs/PQ_RUST_LIBRARY_EVALUATION.md) — proposals, not adopted.
- [Consensus Requirements](docs/CONSENSUS_REQUIREMENTS.md) — requirements before a consensus design is selected.
- [Network Protocol](docs/NETWORK_PROTOCOL.md) — future transport and network protocol boundaries.
- [Institutional Layer](docs/INSTITUTIONAL_LAYER.md) — future external services and institutional interfaces.

### Decisions, migration, and stewardship

- [Architecture Decisions](docs/DECISIONS.md) — adopted and unresolved design decisions.
- [Migration from Rift](docs/MIGRATION_FROM_RIFT.md) — treatment of legacy prototype material.
- [Open Source and Transparency](docs/OPEN_SOURCE_AND_TRANSPARENCY.md) — public development and evidence practices.
- [Licensing and IP Policy](docs/LICENSING_AND_IP_POLICY.md) — repository license and intellectual-property boundaries.
- [License split proposal](docs/LICENSE_SPLIT_PROPOSAL.md) and [naming policy](docs/TRADEMARK_AND_NAMING_POLICY.md) — background for the license decision; the repository is under BUSL-1.1 from the commit that changed `LICENSE`.
- [Contributing](CONTRIBUTING.md) — contribution and review requirements.
- [Security Policy](SECURITY.md) — responsible vulnerability reporting.

## 12. License, identity, and responsible use

From the commit that introduced the current root [LICENSE](LICENSE) onward, this repository is distributed under the **Business Source License 1.1** (`BUSL-1.1`), with the Additional Use Grant, Change Date (2030-11-23) and Change License (Apache License 2.0) stated in that file. In plain words: the source stays public so that anyone can read, verify, reproduce and test it; production use is allowed except a *Competing Use* (offering this work, a derivative, or a network or service built on it to third parties, other than one operated or authorized by the licensor); each version becomes Apache-2.0 on its change date or four years after its first publication, whichever is earlier. The BSL is source-available, not an OSI open-source license. Versions published before the change remain under the Apache License 2.0 for everyone who received them ([LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt)). See [Licensing and IP Policy](docs/LICENSING_AND_IP_POLICY.md), [License decision](docs/DECISIONS.md) and [License split proposal](docs/LICENSE_SPLIT_PROPOSAL.md) (kept as background).

This repository is not a bank, payment service, custodian, exchange, deposit-taking institution, live settlement network, reserve attestation, or regulatory authorization. Nothing here promises redemption, solvency, deposit insurance, or legal enforceability. A production deployment would require independent implementation, security, operational, custody, reserve, privacy, legal, and jurisdiction-specific regulatory evidence.

---

**Project home:** [RFT-SIRM Research and Engineering Hub — UltraCore-RFT](https://github.com/RFT-SIRM/UltraCore-RFT) · **Financial specification:** [SIRM Financial Infrastructure](https://github.com/RFT-SIRM/SIRM-Financial-Infrastructure)
