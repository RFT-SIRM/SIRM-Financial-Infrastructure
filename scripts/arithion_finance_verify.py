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
    """Compile financial formulas from ARITHION source and apply exact Rat functions."""

    def __init__(self) -> None:
        self.source_path = ROOT / "arithion/financial_core.ar"
        require(self.source_path.is_file(), "ARITHION financial source module is missing")
        self.source = self.source_path.read_text(encoding="utf-8")
        self.checkers = {}
        self.counts: dict[str, int] = {}
        self.negative_checks = 0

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

    def evaluate(self, name: str, *values: int):
        current = self.checker(name)
        for value in values:
            require(type(value) is int, f"{name}: source-language inputs must be exact integers")
            current = evaluate_term(
                ApplyFunction(
                    Const(current, current.function_type),
                    rational(Fraction(value, 1)),
                )
            )
        return current

    def check(self, name: str, *values: int) -> None:
        require(all(value >= 0 for value in values),
                f"{name}: financial amount inputs must be non-negative")
        require(self.evaluate(name, *values) is True,
                f"ARITHION typed source formula {name!r} returned false")
        self.counts[name] = self.counts.get(name, 0) + 1

    def check_signed(self, name: str, *values: int) -> None:
        require(self.evaluate(name, *values) is True,
                f"ARITHION signed source formula {name!r} returned false")
        self.counts[name] = self.counts.get(name, 0) + 1

    def expect_false(self, name: str, *values: int) -> None:
        require(self.evaluate(name, *values) is False,
                f"ARITHION negative control {name!r} accepted a deliberately false identity")
        self.negative_checks += 1

    def negative_controls(self) -> int:
        controls = (
            ("increase_identity", (5, 2, 8)),
            ("decrease_identity", (3, 4, 8)),
            ("transfer_pair_identity", (10, 5, 4, 10)),
            ("journal_balance_identity", (-5, 4)),
            ("fee_identity", (99, 1, 101)),
            ("supply_identity", (100, 10, 89)),
            ("holders4_identity", (1, 2, 3, 5, 12)),
            ("migration_identity", (5, 3, 7, 2, 2)),
            ("migration_step_identity", (1, 1, 3, 1, 2, 3)),
            ("genesis_identity", (100, 13_090, 1, 1_000_000, 0)),
            ("vault3_identity", (5, 4, 3, 13)),
        )
        for name, values in controls:
            self.expect_false(name, *values)
        return len(controls)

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


def signed_integer(value, label: str) -> int:
    """Parse a signed clock value; negative advances are valid test inputs that must be rejected."""
    if type(value) is int:
        return value
    if isinstance(value, str) and re.fullmatch(r"(?:0|[1-9][0-9]*|-[1-9][0-9]*)", value):
        try:
            return int(value)
        except ValueError as exc:
            raise AssertionError(f"{label}: invalid signed integer string") from exc
    raise AssertionError(f"{label}: expected a canonical signed integer, got {value!r}")


def verify_ledger_operations(typed: TypedFinancialArithmetic) -> tuple[int, int]:
    """Replay every holder-ledger operation and check all balance transitions in ARITHION."""
    document = read_json(ROOT / "engineering/ledger_core/results/ledger_trace_v0.json")
    trace = document.get("trace", {})
    accounts = integer(trace.get("accounts"), "ledger account count")
    assets = integer(trace.get("assets"), "ledger asset count")
    operations = trace.get("ops")
    outcomes = trace.get("outcomes")
    require(accounts == 4 and assets == 2,
            "typed holder formulas currently require four accounts and two assets")
    require(isinstance(operations, list) and isinstance(outcomes, str)
            and len(operations) == len(outcomes),
            "ledger operation and outcome vectors differ in length")

    balances = [[0 for _ in range(assets)] for _ in range(accounts)]
    supply = [[0, 0, 0] for _ in range(assets)]
    checkpoints = {
        integer(checkpoint["after"], "ledger checkpoint index"): checkpoint
        for checkpoint in trace.get("checkpoints", [])
    }
    max_u128 = 2**128 - 1

    for index, operation in enumerate(operations):
        require(isinstance(operation, list) and operation,
                f"ledger operation {index} is malformed")
        kind, outcome = operation[0], outcomes[index]

        if kind == "transfer":
            _, raw_source, raw_destination, raw_asset, raw_amount = operation
            source = integer(raw_source, f"ledger operation {index} source")
            destination = integer(raw_destination, f"ledger operation {index} destination")
            asset = integer(raw_asset, f"ledger operation {index} asset")
            amount = integer(raw_amount, f"ledger operation {index} amount")
            require(source < accounts and destination < accounts and asset < assets,
                    f"ledger operation {index}: index outside domain")
            before_source = balances[source][asset]
            before_destination = balances[destination][asset]
            accepted = source == destination or amount <= before_source
            require(outcome == ("o" if accepted else "r"),
                    f"ledger operation {index}: transfer outcome mismatch")
            if accepted and source != destination:
                balances[source][asset] -= amount
                balances[destination][asset] += amount
                typed.check("decrease_identity", balances[source][asset], amount, before_source)
                typed.check("increase_identity", before_destination, amount, balances[destination][asset])
                typed.check_signed("journal_balance_identity", -amount, amount)
            typed.check(
                "transfer_pair_identity",
                before_source,
                before_destination,
                balances[source][asset],
                balances[destination][asset],
            )

        elif kind == "issue":
            _, raw_recipient, raw_asset, raw_amount = operation
            recipient = integer(raw_recipient, f"ledger operation {index} recipient")
            asset = integer(raw_asset, f"ledger operation {index} asset")
            amount = integer(raw_amount, f"ledger operation {index} amount")
            require(recipient < accounts and asset < assets,
                    f"ledger operation {index}: index outside domain")
            require(outcome == "o", f"ledger operation {index}: issuance outcome mismatch")
            before_balance = balances[recipient][asset]
            before_minted, before_outstanding = supply[asset][0], supply[asset][2]
            balances[recipient][asset] += amount
            supply[asset][0] += amount
            supply[asset][2] += amount
            typed.check("increase_identity", before_balance, amount, balances[recipient][asset])
            typed.check("increase_identity", before_minted, amount, supply[asset][0])
            typed.check("increase_identity", before_outstanding, amount, supply[asset][2])

        elif kind == "burn":
            _, raw_holder, raw_asset, raw_amount = operation
            holder = integer(raw_holder, f"ledger operation {index} holder")
            asset = integer(raw_asset, f"ledger operation {index} asset")
            amount = integer(raw_amount, f"ledger operation {index} amount")
            require(holder < accounts and asset < assets,
                    f"ledger operation {index}: index outside domain")
            before_balance = balances[holder][asset]
            before_burned, before_outstanding = supply[asset][1], supply[asset][2]
            accepted = amount <= before_balance
            require(outcome == ("o" if accepted else "r"),
                    f"ledger operation {index}: burn outcome mismatch")
            if accepted:
                balances[holder][asset] -= amount
                supply[asset][1] += amount
                supply[asset][2] -= amount
                typed.check("decrease_identity", balances[holder][asset], amount, before_balance)
                typed.check("increase_identity", before_burned, amount, supply[asset][1])
                typed.check("decrease_identity", supply[asset][2], amount, before_outstanding)
        else:
            raise AssertionError(f"ledger operation {index}: unsupported operation {kind!r}")

        for asset in range(assets):
            minted, burned, outstanding = supply[asset]
            typed.check("supply_identity", minted, burned, outstanding)
            typed.check(
                "holders4_identity",
                balances[0][asset],
                balances[1][asset],
                balances[2][asset],
                balances[3][asset],
                outstanding,
            )
        require(all(0 <= value <= max_u128 for row in balances for value in row),
                f"ledger operation {index}: balance outside u128 range")

        checkpoint = checkpoints.get(index + 1)
        if checkpoint is not None:
            require(checkpoint["balances"] == [[str(value) for value in row] for row in balances],
                    f"ledger checkpoint {index + 1}: balance replay mismatch")
            require(checkpoint["supply"] == [[str(value) for value in row] for row in supply],
                    f"ledger checkpoint {index + 1}: supply replay mismatch")

    final = trace.get("final", {})
    require(final.get("balances") == [[str(value) for value in row] for row in balances],
            "ledger final balance replay mismatch")
    require(final.get("supply") == [[str(value) for value in row] for row in supply],
            "ledger final supply replay mismatch")

    founder_vectors = document.get("founder")
    require(isinstance(founder_vectors, list) and founder_vectors,
            "founder allocation boundary vectors are missing")
    scale, rate = 1_000_000, 13_090
    for index, vector in enumerate(founder_vectors):
        total = integer(vector.get("total"), f"founder vector {index} total")
        founder = integer(vector.get("founder"), f"founder vector {index} allocation")
        remaining = integer(vector.get("remaining"), f"founder vector {index} remaining")
        product = total * rate
        quotient, remainder = divmod(product, scale)
        require(founder == quotient and remaining == total - founder,
                f"founder vector {index}: quotient or pool mismatch")
        require(remainder < scale,
                f"founder vector {index}: quotient remainder is out of range")
        require(vector.get("fits_u128") is (product <= max_u128),
                f"founder vector {index}: u128 classification mismatch")
        typed.check("genesis_identity", total, rate, founder, scale, remainder)
        typed.check("genesis_pool_identity", total, founder, remaining)

    return len(operations), len(founder_vectors)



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


def verify_fees(audit: CertificateAudit, typed: TypedFinancialArithmetic) -> tuple[int, int]:
    """Replay all fee/issuance operations and verify each leg as an exact balanced posting."""
    document = read_json(FEE_TRACE)
    trace = document.get("trace", {})
    accounts = integer(trace.get("accounts"), "fee account count")
    assets = integer(trace.get("assets"), "fee asset count")
    operations = trace.get("ops")
    outcomes = trace.get("outcomes")
    require(accounts == 4 and assets == 2,
            "typed fee formulas currently require four accounts and two assets")
    require(isinstance(operations, list) and isinstance(outcomes, str)
            and len(operations) == len(outcomes),
            "fee operation and outcome vectors differ in length")

    balances = [[0 for _ in range(assets)] for _ in range(accounts)]
    issued = [0 for _ in range(assets)]
    checkpoints = {
        integer(checkpoint["after"], "fee checkpoint index"): checkpoint
        for checkpoint in trace.get("checkpoints", [])
    }
    accepted_fees = 0

    for index, operation in enumerate(operations):
        require(isinstance(operation, list) and operation,
                f"fee operation {index} is malformed")
        kind, outcome = operation[0], outcomes[index]

        if kind == "issue":
            _, raw_account, raw_asset, raw_amount = operation
            account = integer(raw_account, f"fee issue {index} account")
            asset = integer(raw_asset, f"fee issue {index} asset")
            amount = integer(raw_amount, f"fee issue {index} amount")
            require(account < accounts and asset < assets,
                    f"fee issue {index}: index outside domain")
            require(outcome == "o", f"fee issue {index}: issuance outcome mismatch")
            before = balances[account][asset]
            balances[account][asset] += amount
            issued[asset] += amount
            typed.check("increase_identity", before, amount, balances[account][asset])

        elif kind == "fee":
            _, raw_payer, raw_beneficiary, raw_collector, raw_asset, raw_gross, raw_fee = operation
            payer = integer(raw_payer, f"fee operation {index} payer")
            beneficiary = integer(raw_beneficiary, f"fee operation {index} beneficiary")
            collector = integer(raw_collector, f"fee operation {index} collector")
            asset = integer(raw_asset, f"fee operation {index} asset")
            gross = integer(raw_gross, f"fee operation {index} gross")
            fee = integer(raw_fee, f"fee operation {index} fee")
            require(max(payer, beneficiary, collector) < accounts and asset < assets,
                    f"fee operation {index}: index outside domain")

            if fee > gross:
                expected = "e"
            elif gross > balances[payer][asset]:
                expected = "i"
            else:
                expected = "o"
            require(outcome == expected,
                    f"fee operation {index}: expected outcome {expected!r}, received {outcome!r}")

            if outcome == "o":
                net = gross - fee
                typed.check("fee_identity", net, fee, gross)
                audit.check(f"fee operation {index}", add(q(net), q(fee)), q(gross), gross)

                if payer != beneficiary:
                    before_payer = balances[payer][asset]
                    before_beneficiary = balances[beneficiary][asset]
                    balances[payer][asset] -= net
                    balances[beneficiary][asset] += net
                    typed.check("decrease_identity", balances[payer][asset], net, before_payer)
                    typed.check("increase_identity", before_beneficiary, net, balances[beneficiary][asset])
                    typed.check(
                        "transfer_pair_identity",
                        before_payer,
                        before_beneficiary,
                        balances[payer][asset],
                        balances[beneficiary][asset],
                    )
                    typed.check_signed("journal_balance_identity", -net, net)

                if payer != collector:
                    before_payer = balances[payer][asset]
                    before_collector = balances[collector][asset]
                    balances[payer][asset] -= fee
                    balances[collector][asset] += fee
                    typed.check("decrease_identity", balances[payer][asset], fee, before_payer)
                    typed.check("increase_identity", before_collector, fee, balances[collector][asset])
                    typed.check(
                        "transfer_pair_identity",
                        before_payer,
                        before_collector,
                        balances[payer][asset],
                        balances[collector][asset],
                    )
                    typed.check_signed("journal_balance_identity", -fee, fee)

                accepted_fees += 1

        else:
            raise AssertionError(f"fee operation {index}: unsupported operation {kind!r}")

        require(all(value >= 0 for row in balances for value in row),
                f"fee operation {index}: negative balance")
        for asset in range(assets):
            typed.check(
                "holders4_identity",
                balances[0][asset],
                balances[1][asset],
                balances[2][asset],
                balances[3][asset],
                issued[asset],
            )

        checkpoint = checkpoints.get(index + 1)
        if checkpoint is not None:
            require(checkpoint["balances"] == [[str(value) for value in row] for row in balances],
                    f"fee checkpoint {index + 1}: balance replay mismatch")

    require(trace.get("final") == [[str(value) for value in row] for row in balances],
            "fee final balance replay mismatch")
    require(accepted_fees > 0, "fee trace contains no accepted fee operations")
    return len(operations), accepted_fees




def typed_move(
    typed: TypedFinancialArithmetic,
    balances: list[list[int]],
    source: int,
    destination: int,
    asset: int,
    amount: int,
    label: str,
) -> None:
    """Apply one exact account-to-account move and check local and signed journal identities."""
    before_source = balances[source][asset]
    before_destination = balances[destination][asset]
    require(before_source >= amount, f"{label}: debit is not funded")
    if source != destination:
        balances[source][asset] -= amount
        balances[destination][asset] += amount
        typed.check("decrease_identity", balances[source][asset], amount, before_source)
        typed.check("increase_identity", before_destination, amount, balances[destination][asset])
        typed.check(
            "transfer_pair_identity",
            before_source,
            before_destination,
            balances[source][asset],
            balances[destination][asset],
        )
        typed.check_signed("journal_balance_identity", -amount, amount)


def parse_balance_matrix(raw, accounts: int, assets: int, label: str) -> list[list[int]]:
    require(isinstance(raw, list) and len(raw) == accounts,
            f"{label}: account count mismatch")
    balances = []
    for account, row in enumerate(raw):
        require(isinstance(row, list) and len(row) == assets,
                f"{label}: asset count mismatch for account {account}")
        balances.append([
            integer(value, f"{label} account {account} asset {asset}")
            for asset, value in enumerate(row)
        ])
    return balances


def verify_escrow_corpora(typed: TypedFinancialArithmetic) -> tuple[int, int, int, int, int]:
    """Replay standalone escrow, time-lock and dispute traces through exact balance identities."""
    single = read_json(ROOT / "engineering/ledger_core/results/escrow_trace_v0.json")
    timelock = read_json(ROOT / "engineering/ledger_core/results/timelock_trace_v0.json")
    disputes = read_json(ROOT / "engineering/ledger_core/results/dispute_trace_v0.json")
    total_operations = 0
    transfer_count = 0
    negative_time_rejections = 0

    accounts = integer(single.get("accounts"), "escrow account count")
    assets = integer(single.get("assets"), "escrow asset count")
    episodes = single.get("episodes")
    require(accounts == 4 and assets == 2 and isinstance(episodes, list) and len(episodes) == 1500,
            "single-record escrow corpus shape changed")
    for episode_index, episode in enumerate(episodes):
        label = f"escrow episode {episode_index}"
        vault = integer(episode.get("vault"), f"{label} vault")
        require(vault < accounts, f"{label}: vault outside account range")
        balances = [[0 for _ in range(assets)] for _ in range(accounts)]
        issued = [0 for _ in range(assets)]
        record = None
        phase = "ready"
        operations, outcomes = episode.get("ops"), episode.get("outcomes")
        require(isinstance(operations, list) and isinstance(outcomes, str)
                and len(operations) == len(outcomes), f"{label}: operations/outcomes mismatch")

        for index, operation in enumerate(operations):
            total_operations += 1
            kind, outcome = operation[0], outcomes[index]
            if kind == "issue":
                _, raw_account, raw_asset, raw_amount = operation
                account = integer(raw_account, f"{label} issue account")
                asset = integer(raw_asset, f"{label} issue asset")
                amount = integer(raw_amount, f"{label} issue amount")
                require(account < accounts and asset < assets and account != vault and outcome == "o",
                        f"{label}: invalid issue event")
                before = balances[account][asset]
                balances[account][asset] += amount
                issued[asset] += amount
                typed.check("increase_identity", before, amount, balances[account][asset])

            elif kind == "open":
                _, raw_depositor, raw_beneficiary, raw_asset, raw_amount = operation
                depositor = integer(raw_depositor, f"{label} depositor")
                beneficiary = integer(raw_beneficiary, f"{label} beneficiary")
                asset = integer(raw_asset, f"{label} asset")
                amount = integer(raw_amount, f"{label} amount")
                if phase != "ready":
                    expected = "n"
                elif vault in (depositor, beneficiary):
                    expected = "v"
                elif amount == 0:
                    expected = "z"
                elif depositor >= accounts or beneficiary >= accounts or asset >= assets:
                    expected = "u"
                elif amount > balances[depositor][asset]:
                    expected = "i"
                else:
                    expected = "o"
                require(outcome == expected,
                        f"{label} open {index}: expected {expected!r}, received {outcome!r}")
                if outcome == "o":
                    typed_move(typed, balances, depositor, vault, asset, amount, f"{label} open {index}")
                    transfer_count += 1
                    record = (depositor, beneficiary, asset, amount)
                    phase = "pending"

            elif kind in ("release", "cancel"):
                expected = "o" if phase == "pending" else "p"
                require(outcome == expected,
                        f"{label} {kind} {index}: expected {expected!r}, received {outcome!r}")
                if outcome == "o":
                    depositor, beneficiary, asset, amount = record
                    recipient = beneficiary if kind == "release" else depositor
                    typed_move(typed, balances, vault, recipient, asset, amount,
                               f"{label} {kind} {index}")
                    transfer_count += 1
                    phase = "released" if kind == "release" else "cancelled"
            else:
                raise AssertionError(f"{label}: unsupported operation {kind!r}")

        require(episode.get("phase") == phase, f"{label}: final phase mismatch")
        expected_balances = parse_balance_matrix(episode.get("final"), accounts, assets, label)
        require(expected_balances == balances, f"{label}: final balance replay mismatch")
        for asset in range(assets):
            typed.check(
                "holders4_identity",
                balances[0][asset], balances[1][asset], balances[2][asset], balances[3][asset],
                issued[asset],
            )
            pending = record[3] if phase == "pending" and record and record[2] == asset else 0
            typed.check("vault3_identity", pending, 0, 0, balances[vault][asset])

    def replay_pooled(document: dict, with_disputes: bool, corpus_name: str) -> int:
        nonlocal total_operations, transfer_count, negative_time_rejections
        accounts = integer(document.get("accounts"), f"{corpus_name} account count")
        assets = integer(document.get("assets"), f"{corpus_name} asset count")
        ids = integer(document.get("ids"), f"{corpus_name} escrow ID count")
        episodes = document.get("episodes")
        require(accounts == 4 and assets == 2 and ids == 3
                and isinstance(episodes, list) and len(episodes) == 1500,
                f"{corpus_name} corpus shape changed")
        for episode_index, episode in enumerate(episodes):
            label = f"{corpus_name} episode {episode_index}"
            vault = integer(episode.get("vault"), f"{label} vault")
            deadlines = [integer(value, f"{label} deadline") for value in episode.get("deadlines", [])]
            now = integer(episode.get("start"), f"{label} start time")
            require(vault < accounts and len(deadlines) == ids,
                    f"{label}: invalid vault or deadline schedule")
            balances = [[0 for _ in range(assets)] for _ in range(accounts)]
            issued = [0 for _ in range(assets)]
            records = {}
            filings = {}
            operations, outcomes = episode.get("ops"), episode.get("outcomes")
            require(isinstance(operations, list) and isinstance(outcomes, str)
                    and len(operations) == len(outcomes), f"{label}: operations/outcomes mismatch")

            for index, operation in enumerate(operations):
                total_operations += 1
                kind, outcome = operation[0], outcomes[index]
                if kind == "issue":
                    _, raw_account, raw_asset, raw_amount = operation
                    account = integer(raw_account, f"{label} issue account")
                    asset = integer(raw_asset, f"{label} issue asset")
                    amount = integer(raw_amount, f"{label} issue amount")
                    require(account < accounts and asset < assets and account != vault and outcome == "o",
                            f"{label}: invalid issue event")
                    before = balances[account][asset]
                    balances[account][asset] += amount
                    issued[asset] += amount
                    typed.check("increase_identity", before, amount, balances[account][asset])

                elif kind == "open":
                    _, raw_id, raw_depositor, raw_beneficiary, raw_asset, raw_amount = operation
                    escrow_id = integer(raw_id, f"{label} open ID")
                    depositor = integer(raw_depositor, f"{label} depositor")
                    beneficiary = integer(raw_beneficiary, f"{label} beneficiary")
                    asset = integer(raw_asset, f"{label} asset")
                    amount = integer(raw_amount, f"{label} amount")
                    if with_disputes and escrow_id in filings:
                        expected = "x"
                    elif escrow_id >= ids:
                        expected = "w"
                    elif escrow_id in records:
                        expected = "k"
                    elif now >= deadlines[escrow_id]:
                        expected = "d"
                    elif vault in (depositor, beneficiary):
                        expected = "v"
                    elif amount == 0:
                        expected = "z"
                    elif depositor >= accounts or beneficiary >= accounts or asset >= assets:
                        expected = "u"
                    elif amount > balances[depositor][asset]:
                        expected = "i"
                    else:
                        expected = "o"
                    require(outcome == expected,
                            f"{label} open {index}: expected {expected!r}, received {outcome!r}")
                    if outcome == "o":
                        typed_move(typed, balances, depositor, vault, asset, amount,
                                   f"{label} open {index}")
                        transfer_count += 1
                        records[escrow_id] = [depositor, beneficiary, asset, amount, "pending"]

                elif kind == "advance":
                    next_time = signed_integer(operation[1], f"{label} next time")
                    expected = "t" if next_time <= now else "o"
                    if next_time < 0:
                        require(outcome == "t",
                                f"{label} advance {index}: a negative clock must be rejected")
                        negative_time_rejections += 1
                    require(outcome == expected,
                            f"{label} advance {index}: expected {expected!r}, received {outcome!r}")
                    if outcome == "o":
                        now = next_time

                elif kind == "dispute" and with_disputes:
                    escrow_id = integer(operation[1], f"{label} dispute ID")
                    principal = integer(operation[2], f"{label} dispute principal")
                    claimant = integer(operation[3], f"{label} claimant")
                    if escrow_id >= ids or escrow_id not in records:
                        expected = "w"
                    elif records[escrow_id][4] != "pending":
                        expected = "n"
                    elif now >= deadlines[escrow_id]:
                        expected = "d"
                    elif escrow_id in filings:
                        expected = "a"
                    elif claimant not in (records[escrow_id][0], records[escrow_id][1]):
                        expected = "c"
                    else:
                        expected = "o"
                    require(outcome == expected,
                            f"{label} dispute {index}: expected {expected!r}, received {outcome!r}")
                    if outcome == "o":
                        filings[escrow_id] = [principal, claimant, now]

                elif kind in ("release", "cancel", "expire"):
                    escrow_id = integer(operation[1], f"{label} settlement ID")
                    if with_disputes and escrow_id in filings:
                        expected = "x"
                    elif escrow_id >= ids or escrow_id not in records:
                        expected = "w"
                    elif records[escrow_id][4] != "pending":
                        expected = "n"
                    elif kind == "expire" and now < deadlines[escrow_id]:
                        expected = "e"
                    elif kind != "expire" and now >= deadlines[escrow_id]:
                        expected = "d"
                    else:
                        expected = "o"
                    require(outcome == expected,
                            f"{label} {kind} {index}: expected {expected!r}, received {outcome!r}")
                    if outcome == "o":
                        depositor, beneficiary, asset, amount, _ = records[escrow_id]
                        recipient = beneficiary if kind == "release" else depositor
                        typed_move(typed, balances, vault, recipient, asset, amount,
                                   f"{label} {kind} {index}")
                        transfer_count += 1
                        records[escrow_id][4] = {
                            "release": "released",
                            "cancel": "cancelled",
                            "expire": "expired",
                        }[kind]
                else:
                    raise AssertionError(f"{label}: unsupported operation {kind!r}")

            phases = [records[i][4] if i in records else "none" for i in range(ids)]
            require(episode.get("now") == now and episode.get("phases") == phases,
                    f"{label}: final clock or phase replay mismatch")
            expected_balances = parse_balance_matrix(episode.get("final"), accounts, assets, label)
            require(expected_balances == balances, f"{label}: final balance replay mismatch")
            if with_disputes:
                final_filings = [filings.get(i) for i in range(ids)]
                require(episode.get("filings") == final_filings,
                        f"{label}: final dispute filings mismatch")

            for asset in range(assets):
                typed.check(
                    "holders4_identity",
                    balances[0][asset], balances[1][asset], balances[2][asset], balances[3][asset],
                    issued[asset],
                )
                pending = [
                    records[i][3] if i in records and records[i][4] == "pending"
                    and records[i][2] == asset else 0
                    for i in range(ids)
                ]
                typed.check("vault3_identity", pending[0], pending[1], pending[2], balances[vault][asset])

        return len(episodes)

    timelock_count = replay_pooled(timelock, False, "timelock")
    dispute_count = replay_pooled(disputes, True, "dispute")
    return len(episodes), timelock_count, dispute_count, total_operations + transfer_count, negative_time_rejections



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
    ledger_operations, founder_vectors = verify_ledger_operations(typed)

    audit = CertificateAudit()
    migration_count = verify_migration(audit, typed)
    fee_operations, fee_count = verify_fees(audit, typed)
    escrow_episodes, timelock_episodes, dispute_episodes, escrow_work, negative_time_rejections = verify_escrow_corpora(typed)
    negative_controls = typed.negative_controls()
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
    print(f"TYPED_LEDGER_OPERATIONS={ledger_operations}")
    print(f"TYPED_FOUNDER_VECTORS={founder_vectors}")
    print(f"MIGRATION_CERTIFICATES={migration_count}")
    print(f"FEE_OPERATIONS_REPLAYED={fee_operations}")
    print(f"FEE_CERTIFICATES={fee_count}")
    print(f"ESCROW_EPISODES_REPLAYED={escrow_episodes}")
    print(f"TIMELOCK_EPISODES_REPLAYED={timelock_episodes}")
    print(f"DISPUTE_EPISODES_REPLAYED={dispute_episodes}")
    print(f"ESCROW_AND_LOCK_OPERATIONS={escrow_work}")
    print(f"NEGATIVE_TIME_REJECTIONS={negative_time_rejections}")
    print(f"NEGATIVE_CONTROLS_REJECTED={negative_controls}")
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
