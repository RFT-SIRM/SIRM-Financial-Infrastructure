#!/usr/bin/env python3
"""Independently verify selected SIRM financial arithmetic with pinned ARITHION."""

from __future__ import annotations

import json
import re
from fractions import Fraction
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path

from arithion.core import ApplyFunction, Const, evaluate as evaluate_term, rational
from arithion.core import independent_proof_verifier_v2 as independent
from arithion.language import compile_sources, evaluate_program
from arithion.core import proof_kernel_v2 as kernel
from arithion.core.proof_object_v2 import dumps_proof, loads_proof

ROOT = Path(__file__).resolve().parents[1]
ARITHION_VERSION = "0.2.1"
ARITHION_REVISION = "57f6454d4caecd32f795beae703561c881d8bdf8"
MIGRATION_TRACE = ROOT / "engineering/ledger_core/results/migration_trace_v0.json"
FEE_TRACE = ROOT / "engineering/ledger_core/results/fee_trace_v0.json"
INTEGRATED_TRACES = (
    ("integrated machine", ROOT / "engineering/ledger_core/results/integrated_trace_v0.json"),
    ("integrated resolve machine", ROOT / "engineering/ledger_core/results/integrated_resolve_trace_v0.json"),
)


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(message)


def q(value: int) -> kernel.QConst:
    return kernel.QConst(kernel.Rational(value, 1))


def add(left, right) -> kernel.QAdd:
    return kernel.QAdd(left, right)


def mul(left, right) -> kernel.QMul:
    return kernel.QMul(left, right)


class CertificateAudit:
    """Build one closed equality certificate and send it to both verifiers."""

    def __init__(self) -> None:
        self.count = 0

    def check(self, label: str, left, right, expected_value: int) -> str:
        normal = kernel.Rational(expected_value, 1)
        context = kernel.ProofContext(variables=(), assumptions=())
        proof = kernel.Normalize(left, right, normal)
        payload = dumps_proof(context, proof)

        primary = loads_proof(payload)
        secondary = independent.verify_proof_bytes(payload)

        require(not primary.is_conditional, f"{label}: primary result is conditional")
        require(not secondary.is_conditional, f"{label}: independent result is conditional")
        require(primary.kernel_id == kernel.KERNEL_ID, f"{label}: unexpected primary kernel")
        require(primary.digest_sha256 == secondary.digest_sha256,
                f"{label}: primary and independent digests differ")

        self.count += 1
        return primary.digest_sha256


class TypedFinancialArithmetic:
    """Compile exact financial formulas from ARITHION source and run them on trace values."""

    def __init__(self) -> None:
        self.source_path = ROOT / "arithion/financial_core.ar"
        require(self.source_path.is_file(), "ARITHION financial source module is missing")
        self.source = self.source_path.read_text(encoding="utf-8")
        self.checkers = {}
        self.counts: dict[str, int] = {}

    def checker(self, name: str):
        if name not in self.checkers:
            root_module = f"sirm.audit.{name}"
            root_source = (
                f"module {root_module};\n"
                "import sirm.financial;\n"
                f"run {name};\n"
            )
            program = compile_sources(
                {"sirm.financial": self.source, root_module: root_source},
                root_module,
            )
            checker = evaluate_program(program)
            require(hasattr(checker, "function_type"),
                    f"ARITHION source function {name!r} did not compile to a typed closure")
            self.checkers[name] = checker
        return self.checkers[name]

    def check(self, name: str, *values: int) -> None:
        current = self.checker(name)
        for value in values:
            require(type(value) is int and value >= 0,
                    f"{name}: source-language inputs must be non-negative integers")
            current = evaluate_term(
                ApplyFunction(
                    Const(current, current.function_type),
                    rational(Fraction(value, 1)),
                )
            )
        require(current is True, f"ARITHION typed source formula {name!r} returned false")
        self.counts[name] = self.counts.get(name, 0) + 1

    @property
    def calls(self) -> int:
        return sum(self.counts.values())


def read_json(path: Path) -> dict:
    require(path.is_file(), f"required reference trace is missing: {path.relative_to(ROOT)}")
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise AssertionError(f"cannot read {path.relative_to(ROOT)}: {exc}") from exc


def integer(value, label: str) -> int:
    if type(value) is int:
        parsed = value
    elif isinstance(value, str) and re.fullmatch(r"(?:0|[1-9][0-9]*)", value):
        try:
            parsed = int(value)
        except ValueError as exc:
            raise AssertionError(f"{label}: invalid integer string") from exc
    else:
        raise AssertionError(f"{label}: expected a canonical non-negative integer, got {value!r}")
    require(parsed >= 0, f"{label}: negative amount is outside the Nat ledger model")
    return parsed


def verify_ledger_snapshots(typed: TypedFinancialArithmetic) -> tuple[int, int]:
    """Check the holder-ledger final state and founder boundary vectors in the typed language."""
    document = read_json(ROOT / "engineering/ledger_core/results/ledger_trace_v0.json")
    trace = document.get("trace", {})
    accounts = integer(trace.get("accounts"), "ledger account count")
    assets = integer(trace.get("assets"), "ledger asset count")
    require(accounts == 4 and assets == 2,
            "typed holder reconciliation currently expects four accounts and two assets")
    final = trace.get("final", {})
    raw_balances = final.get("balances")
    raw_supply = final.get("supply")
    require(isinstance(raw_balances, list) and len(raw_balances) == accounts,
            "ledger final balance matrix is malformed")
    balances = []
    for account, row in enumerate(raw_balances):
        require(isinstance(row, list) and len(row) == assets,
                f"ledger final account {account} asset count mismatch")
        balances.append([integer(value, f"ledger final account {account} asset {asset}")
                         for asset, value in enumerate(row)])
    require(isinstance(raw_supply, list) and len(raw_supply) == assets,
            "ledger final supply matrix is malformed")
    for asset, row in enumerate(raw_supply):
        require(isinstance(row, list) and len(row) == 3,
                f"ledger final supply row {asset} is malformed")
        minted, burned, outstanding = [
            integer(value, f"ledger final asset {asset} supply")
            for value in row
        ]
        typed.check("supply_identity", minted, burned, outstanding)
        typed.check(
            "holders4_identity",
            balances[0][asset],
            balances[1][asset],
            balances[2][asset],
            balances[3][asset],
            outstanding,
        )

    vectors = document.get("founder")
    require(isinstance(vectors, list) and vectors, "founder boundary vectors are missing")
    scale, rate = 1_000_000, 13_090
    max_u128 = 2**128 - 1
    for index, vector in enumerate(vectors):
        total = integer(vector.get("total"), f"founder vector {index} total")
        founder = integer(vector.get("founder"), f"founder vector {index} amount")
        remaining = integer(vector.get("remaining"), f"founder vector {index} remaining")
        product = total * rate
        quotient, remainder = divmod(product, scale)
        require(founder == quotient and remaining == total - founder,
                f"founder vector {index}: allocation does not match the reference quotient")
        require(vector.get("fits_u128") is (product <= max_u128),
                f"founder vector {index}: u128 classification mismatch")
        require(remainder < scale, f"founder vector {index}: quotient remainder out of range")
        typed.check("genesis_identity", total, rate, founder, scale, remainder)
        typed.check("genesis_pool_identity", total, founder, remaining)

    return assets, len(vectors)


def verify_migration(audit: CertificateAudit, typed: TypedFinancialArithmetic) -> int:
    document = read_json(MIGRATION_TRACE)
    episodes = document.get("episodes")
    require(isinstance(episodes, list) and episodes, "migration trace has no episodes")

    checked = 0
    for index, episode in enumerate(episodes):
        label = f"migration episode {index}"
        numerator = integer(episode.get("num"), f"{label} numerator")
        denominator = integer(episode.get("den"), f"{label} denominator")
        source = integer(episode["final"].get("total_source"), f"{label} total source")
        target = integer(episode["final"].get("total_target"), f"{label} total target")
        dust = integer(episode["final"].get("dust"), f"{label} dust")

        require(numerator > 0 and denominator > 0, f"{label}: rate must be positive")
        require(dust < denominator, f"{label}: dust is not below the rate denominator")

        operations = episode.get("ops")
        outcomes = episode.get("outcomes")
        require(isinstance(operations, list) and isinstance(outcomes, str)
                and len(operations) == len(outcomes),
                f"{label}: operation and outcome vectors differ in length")
        step_source = 0
        step_target = 0
        step_dust = 0
        for operation_index, operation in enumerate(operations):
            if not operation or operation[0] != "migrate" or outcomes[operation_index] != "o":
                continue
            amount = integer(operation[3], f"{label} operation {operation_index} amount")
            require(amount > 0, f"{label} operation {operation_index}: accepted amount is zero")
            accumulated = step_dust + amount * numerator
            released, next_dust = divmod(accumulated, denominator)
            typed.check("migration_step_identity", step_dust, amount, numerator,
                        released, denominator, next_dust)
            step_source += amount
            step_target += released
            step_dust = next_dust
            require(step_dust < denominator,
                    f"{label} operation {operation_index}: residual out of range")
            typed.check("migration_identity", step_source, numerator,
                        step_target, denominator, step_dust)
        require((step_source, step_target, step_dust) == (source, target, dust),
                f"{label}: replayed migration steps disagree with final totals")
        typed.check("migration_identity", source, numerator, target, denominator, dust)

        lhs = source * numerator
        rhs = target * denominator + dust
        audit.check(
            label,
            mul(q(source), q(numerator)),
            add(mul(q(target), q(denominator)), q(dust)),
            lhs,
        )
        require(lhs == rhs, f"{label}: migration conservation equation failed")
        checked += 1

    return checked


def verify_fees(audit: CertificateAudit, typed: TypedFinancialArithmetic) -> int:
    document = read_json(FEE_TRACE)
    trace = document.get("trace", {})
    operations = trace.get("ops")
    outcomes = trace.get("outcomes")
    require(isinstance(operations, list), "fee trace has no operation list")
    require(isinstance(outcomes, str) and len(outcomes) == len(operations),
            "fee trace outcome count does not match operations")

    checked = 0
    for index, operation in enumerate(operations):
        if not operation or operation[0] != "fee":
            continue

        label = f"fee operation {index}"
        gross = integer(operation[5], f"{label} gross amount")
        fee = integer(operation[6], f"{label} fee amount")
        outcome = outcomes[index]

        if outcome == "e":
            require(fee > gross, f"{label}: fee-exceeds-gross outcome has a valid fee")
            continue
        if outcome == "i":
            require(fee <= gross, f"{label}: insufficient-funds outcome has fee above gross")
            continue
        require(outcome == "o", f"{label}: unexpected outcome code {outcome!r}")
        require(fee <= gross, f"{label}: accepted fee exceeds gross amount")

        net = gross - fee
        typed.check("fee_identity", net, fee, gross)
        audit.check(label, add(q(net), q(fee)), q(gross), gross)
        checked += 1

    require(checked > 0, "fee trace contains no accepted fee operations")
    return checked


def sum_expression(values: list[int]):
    """Build an exact Q expression for a finite sum of non-negative integers."""
    expression = q(0)
    for value in values:
        expression = add(expression, q(value))
    return expression


def verify_integrated_snapshots(audit: CertificateAudit, typed: TypedFinancialArithmetic) -> tuple[int, int, int, int, int]:
    """Audit supply, holder balances, vault backing, and migration in final machine snapshots."""
    episode_count = 0
    request_count = 0
    supply_certificates = 0
    escrow_certificates = 0
    migration_certificates = 0
    valid_phases = {"pending", "released", "cancelled", "expired"}

    for trace_name, path in INTEGRATED_TRACES:
        document = read_json(path)
        accounts = integer(document.get("accounts"), f"{trace_name} account count")
        assets = integer(document.get("assets"), f"{trace_name} asset count")
        require(accounts > 0 and assets > 0, f"{trace_name}: empty account or asset domain")
        episodes = document.get("episodes")
        require(isinstance(episodes, list) and episodes, f"{trace_name}: no episodes")

        for index, episode in enumerate(episodes):
            label = f"{trace_name} episode {index}"
            final = episode.get("final")
            require(isinstance(final, dict), f"{label}: final snapshot is missing")

            raw_balances = final.get("balances")
            require(isinstance(raw_balances, list) and len(raw_balances) == accounts,
                    f"{label}: balance account count mismatch")
            balances: list[list[int]] = []
            for account, row in enumerate(raw_balances):
                require(isinstance(row, list) and len(row) == assets,
                        f"{label}: account {account} asset count mismatch")
                balances.append([
                    integer(value, f"{label} account {account} asset {asset} balance")
                    for asset, value in enumerate(row)
                ])

            supply = final.get("supply")
            require(isinstance(supply, list) and len(supply) == assets,
                    f"{label}: supply asset count mismatch")
            records = final.get("records")
            require(isinstance(records, list), f"{label}: escrow record table is missing")
            vault = integer(episode.get("vault"), f"{label} vault index")
            require(vault < accounts, f"{label}: vault index is outside the account registry")

            pending_by_asset: list[list[int]] = [[] for _ in range(assets)]
            for record_id, record in enumerate(records):
                if record is None:
                    continue
                require(isinstance(record, list) and len(record) == 5,
                        f"{label}: malformed escrow record {record_id}")
                record_asset = integer(record[2], f"{label} escrow {record_id} asset")
                amount = integer(record[3], f"{label} escrow {record_id} amount")
                phase = record[4]
                require(record_asset < assets, f"{label}: escrow {record_id} asset is out of range")
                require(isinstance(phase, str) and phase in valid_phases,
                        f"{label}: escrow {record_id} has an unknown phase")
                if phase == "pending":
                    pending_by_asset[record_asset].append(amount)

            for asset, row in enumerate(supply):
                require(isinstance(row, list) and len(row) == 3,
                        f"{label}: malformed supply row for asset {asset}")
                minted = integer(row[0], f"{label} asset {asset} minted")
                burned = integer(row[1], f"{label} asset {asset} burned")
                outstanding = integer(row[2], f"{label} asset {asset} outstanding")

                typed.check("supply_identity", minted, burned, outstanding)
                audit.check(
                    f"{label} asset {asset} supply conservation",
                    add(q(burned), q(outstanding)),
                    q(minted),
                    minted,
                )
                supply_certificates += 1

                holder_balances = [account[asset] for account in balances]
                require(len(holder_balances) == 4,
                        f"{label}: typed holder formula expects four accounts")
                typed.check("holders4_identity", *holder_balances, outstanding)
                audit.check(
                    f"{label} asset {asset} holder reconciliation",
                    sum_expression(holder_balances),
                    q(outstanding),
                    outstanding,
                )
                supply_certificates += 1

                pending_amounts = pending_by_asset[asset]
                require(len(pending_amounts) <= 3,
                        f"{label}: typed vault formula supports three escrow identifiers")
                padded_pending = pending_amounts + [0] * (3 - len(pending_amounts))
                pending_total = sum(pending_amounts)
                vault_balance = balances[vault][asset]
                typed.check("vault3_identity", *padded_pending, vault_balance)
                audit.check(
                    f"{label} asset {asset} escrow vault backing",
                    sum_expression(pending_amounts),
                    q(vault_balance),
                    pending_total,
                )
                escrow_certificates += 1

            migration = episode.get("migration")
            final_migration = final.get("migration")
            require(isinstance(migration, dict) and isinstance(final_migration, dict),
                    f"{label}: migration configuration or totals are missing")
            numerator = integer(migration.get("num"), f"{label} migration numerator")
            denominator = integer(migration.get("den"), f"{label} migration denominator")
            source = integer(final_migration.get("total_source"), f"{label} migration source total")
            target = integer(final_migration.get("total_target"), f"{label} migration target total")
            dust = integer(final_migration.get("dust"), f"{label} migration residual")
            require(numerator > 0 and denominator > 0, f"{label}: migration rate must be positive")
            require(dust < denominator, f"{label}: migration residual exceeds its denominator")

            typed.check("migration_identity", source, numerator, target, denominator, dust)
            audit.check(
                f"{label} cumulative migration conservation",
                mul(q(source), q(numerator)),
                add(mul(q(target), q(denominator)), q(dust)),
                source * numerator,
            )
            migration_certificates += 1

            requests = episode.get("requests")
            require(isinstance(requests, list), f"{label}: request list is missing")
            request_count += len(requests)
            episode_count += 1

    return (
        episode_count,
        request_count,
        supply_certificates,
        escrow_certificates,
        migration_certificates,
    )


def verify_genesis(audit: CertificateAudit, typed: TypedFinancialArithmetic) -> int:
    ppm_scale = 1_000_000
    founder_rate_ppm = 13_090
    total = 1_000_000_000_000
    founder, fractional_remainder = divmod(total * founder_rate_ppm, ppm_scale)
    unallocated = total - founder

    require(fractional_remainder < ppm_scale, "genesis allocation floor remainder is invalid")
    require(founder + unallocated == total, "genesis allocation does not reconcile")

    typed.check("genesis_identity", total, founder_rate_ppm, founder,
                ppm_scale, fractional_remainder)
    typed.check("genesis_pool_identity", total, founder, unallocated)
    audit.check(
        "founder rate exact identity",
        mul(q(founder_rate_ppm), q(100_000)),
        mul(q(ppm_scale), q(1_309)),
        founder_rate_ppm * 100_000,
    )
    audit.check(
        "documented genesis allocation reconciliation",
        add(q(founder), q(unallocated)),
        q(total),
        total,
    )
    return 2


def main() -> int:
    try:
        installed_version = version("arithion-core")
    except PackageNotFoundError as exc:
        raise SystemExit("ARITHION is not installed in this CI environment") from exc
    require(installed_version == ARITHION_VERSION,
            f"expected ARITHION {ARITHION_VERSION}, found {installed_version}")

    typed = TypedFinancialArithmetic()
    ledger_assets, founder_vectors = verify_ledger_snapshots(typed)

    audit = CertificateAudit()
    migration_count = verify_migration(audit, typed)
    fee_count = verify_fees(audit, typed)
    genesis_count = verify_genesis(audit, typed)
    (
        integrated_episodes,
        integrated_requests,
        supply_count,
        escrow_count,
        integrated_migration_count,
    ) = verify_integrated_snapshots(audit, typed)

    print(f"ARITHION_VERSION={installed_version}")
    print(f"ARITHION_REVISION={ARITHION_REVISION}")
    print("ARITHION_SOURCE_LANGUAGE=PASS")
    print(f"TYPED_LEDGER_ASSETS={ledger_assets}")
    print(f"TYPED_FOUNDER_VECTORS={founder_vectors}")
    print(f"MIGRATION_CERTIFICATES={migration_count}")
    print(f"FEE_CERTIFICATES={fee_count}")
    print(f"GENESIS_CERTIFICATES={genesis_count}")
    print(f"INTEGRATED_EPISODES={integrated_episodes}")
    print(f"INTEGRATED_REQUESTS={integrated_requests}")
    print(f"SUPPLY_CERTIFICATES={supply_count}")
    print(f"ESCROW_BACKING_CERTIFICATES={escrow_count}")
    print(f"INTEGRATED_MIGRATION_CERTIFICATES={integrated_migration_count}")
    print(f"SOURCE_LANGUAGE_CALLS={typed.calls}")
    for name in sorted(typed.counts):
        print(f"SOURCE_LANGUAGE_{name.upper()}={typed.counts[name]}")
    print(f"TOTAL_CERTIFICATES={audit.count}")
    print(f"DUAL_VERIFIER_ACCEPTANCES={audit.count * 2}")
    print("ARITHION_FINANCIAL_AUDIT=PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
