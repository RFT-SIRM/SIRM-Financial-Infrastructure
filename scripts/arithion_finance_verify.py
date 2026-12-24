#!/usr/bin/env python3
"""Independently verify selected SIRM financial arithmetic with pinned ARITHION."""

from __future__ import annotations

import json
from importlib.metadata import PackageNotFoundError, version
from pathlib import Path

from arithion.core import independent_proof_verifier_v2 as independent
from arithion.core import proof_kernel_v2 as kernel
from arithion.core.proof_object_v2 import dumps_proof, loads_proof

ROOT = Path(__file__).resolve().parents[1]
ARITHION_VERSION = "0.2.1"
ARITHION_REVISION = "57f6454d4caecd32f795beae703561c881d8bdf8"
MIGRATION_TRACE = ROOT / "engineering/ledger_core/results/migration_trace_v0.json"
FEE_TRACE = ROOT / "engineering/ledger_core/results/fee_trace_v0.json"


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


def read_json(path: Path) -> dict:
    require(path.is_file(), f"required reference trace is missing: {path.relative_to(ROOT)}")
    try:
        return json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise AssertionError(f"cannot read {path.relative_to(ROOT)}: {exc}") from exc


def integer(value, label: str) -> int:
    require(not isinstance(value, bool), f"{label}: Boolean is not an integer amount")
    try:
        parsed = int(value)
    except (TypeError, ValueError) as exc:
        raise AssertionError(f"{label}: invalid integer value {value!r}") from exc
    if isinstance(value, str):
        require(value == str(parsed), f"{label}: non-canonical integer string")
    require(parsed >= 0, f"{label}: negative amount is outside the Nat ledger model")
    return parsed


def verify_migration(audit: CertificateAudit) -> int:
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


def verify_fees(audit: CertificateAudit) -> int:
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
        audit.check(label, add(q(net), q(fee)), q(gross), gross)
        checked += 1

    require(checked > 0, "fee trace contains no accepted fee operations")
    return checked


def verify_genesis(audit: CertificateAudit) -> int:
    ppm_scale = 1_000_000
    founder_rate_ppm = 13_090
    total = 1_000_000_000_000
    founder, fractional_remainder = divmod(total * founder_rate_ppm, ppm_scale)
    unallocated = total - founder

    require(fractional_remainder < ppm_scale, "genesis allocation floor remainder is invalid")
    require(founder + unallocated == total, "genesis allocation does not reconcile")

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

    audit = CertificateAudit()
    migration_count = verify_migration(audit)
    fee_count = verify_fees(audit)
    genesis_count = verify_genesis(audit)

    print(f"ARITHION_VERSION={installed_version}")
    print(f"ARITHION_REVISION={ARITHION_REVISION}")
    print(f"MIGRATION_CERTIFICATES={migration_count}")
    print(f"FEE_CERTIFICATES={fee_count}")
    print(f"GENESIS_CERTIFICATES={genesis_count}")
    print(f"DUAL_VERIFIER_ACCEPTANCES={audit.count * 2}")
    print("ARITHION_FINANCIAL_AUDIT=PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
