#!/usr/bin/env python3
"""Cross-language differential audit between `tensor-sieve` (Lean 4) and `krein` (Rust).

Runs six property-based parity and harness-validation gates:
1. Canonical 3-way fixture parity (`data/fixtures.json` == Lean == Rust).
2. Codec echo round-trip probes on both drivers.
3. Three-pass determinism check (forward, reversed, fresh process).
4. Boundary & regression corpus (including Issue #1 and Hasse-Weil violation cases).
5. Seeded randomized differential testing (default 1,000 inputs per paired operation).
6. Planted-mutation sensitivity checks verifying the harness detects real regressions.
"""
from __future__ import annotations

import argparse
import json
import random
import subprocess
import sys
from pathlib import Path
from typing import Any


class JsonLineDriver:
    def __init__(self, name: str, cmd: list[str], cwd: Path) -> None:
        self.name = name
        self.proc = subprocess.Popen(
            cmd,
            cwd=str(cwd),
            stdin=subprocess.PIPE,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            text=True,
            bufsize=1,
        )

    def call(self, req: dict[str, Any]) -> dict[str, Any]:
        assert self.proc.stdin is not None and self.proc.stdout is not None
        self.proc.stdin.write(json.dumps(req, separators=(",", ":")) + "\n")
        self.proc.stdin.flush()
        line = self.proc.stdout.readline()
        if not line:
            stderr = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"{self.name} exited unexpectedly. stderr:\n{stderr}")
        try:
            return json.loads(line)
        except json.JSONDecodeError as exc:
            stderr = self.proc.stderr.read() if self.proc.stderr else ""
            raise RuntimeError(f"{self.name} emitted non-JSON {line!r}. stderr:\n{stderr}") from exc

    def close(self) -> None:
        if self.proc.stdin:
            self.proc.stdin.close()
        self.proc.wait(timeout=30)


def random_witness(rng: random.Random, base_witnesses: list[dict[str, Any]]) -> dict[str, Any]:
    mode = rng.randrange(4)
    if mode == 0:
        w = dict(rng.choice(base_witnesses))
        field_to_perturb = rng.choice(
            [
                "none",
                "prime",
                "extension_degree",
                "field_size",
                "genus",
                "multiplicity_m",
                "projective_points",
                "branch_degree",
                "deduced_upper_bound",
                "crossed_characteristic_p",
                "phi_nonzero_verified",
                "vanishing_verified",
            ]
        )
        if field_to_perturb == "prime":
            w["prime"] = rng.choice([0, 1, 4, 6, 9, 15, 29])
        elif field_to_perturb == "extension_degree":
            w["extension_degree"] = rng.choice([0, 1, 2, 3])
        elif field_to_perturb == "field_size":
            w["field_size"] = max(0, w["field_size"] + rng.choice([-1, 0, 1, 5]))
        elif field_to_perturb == "genus":
            w["genus"] = rng.choice([0, 1, 2, 3])
        elif field_to_perturb == "multiplicity_m":
            w["multiplicity_m"] = rng.choice([0, 1, 5, 6, 7, 30])
        elif field_to_perturb == "projective_points":
            w["projective_points"] = max(0, w["projective_points"] + rng.randint(-15, 20))
        elif field_to_perturb == "branch_degree":
            w["branch_degree"] = rng.choice([0, 1, 2, 3, 4])
        elif field_to_perturb == "deduced_upper_bound":
            w["deduced_upper_bound"] = max(0, w["deduced_upper_bound"] + rng.choice([-2, -1, 0, 1, 2]))
        elif field_to_perturb == "crossed_characteristic_p":
            w["crossed_characteristic_p"] = not w["crossed_characteristic_p"]
        elif field_to_perturb == "phi_nonzero_verified":
            w["phi_nonzero_verified"] = not w["phi_nonzero_verified"]
        elif field_to_perturb == "vanishing_verified":
            w["vanishing_verified"] = not w["vanishing_verified"]
        return w

    prime = rng.choice([0, 1, 2, 3, 4, 5, 6, 7, 11, 13, 17, 19, 29])
    ext = rng.choice([0, 1, 2])
    q = prime**ext if ext > 0 else 1
    genus = rng.choice([0, 1, 2])
    m = rng.choice([0, 1, 2, 3, 5, 6, 7])
    subset_size = rng.randint(0, 20)
    poly_degree = rng.randint(0, 160)
    branch_degree = 3 if genus == 1 else genus
    subset_bound = (poly_degree // m) if m > 0 else 0
    expected_bound = (1 + 2 * subset_bound + branch_degree) if genus == 1 else (1 + prime * subset_bound)
    deduced = expected_bound if rng.random() < 0.7 else expected_bound + rng.choice([-1, 1])
    pts = rng.randint(0, max(1, q + 2 * genus * 6 + 5))
    return {
        "fixture_id": "fuzz_witness",
        "prime": prime,
        "extension_degree": ext,
        "field_size": q if rng.random() < 0.8 else q + 1,
        "genus": genus,
        "engine": "hasse_hyperderivative",
        "subset_size": subset_size,
        "projective_points": pts,
        "multiplicity_m": m,
        "degree_a": 10,
        "blocks_b": 3,
        "poly_degree": poly_degree,
        "branch_degree": branch_degree,
        "deduced_upper_bound": deduced,
        "crossed_characteristic_p": (m >= prime) if rng.random() < 0.75 else (m < prime),
        "phi_nonzero_verified": rng.random() < 0.85,
        "vanishing_verified": rng.random() < 0.85,
    }


def build_boundary_corpus(base_witnesses: list[dict[str, Any]]) -> list[dict[str, Any]]:
    reqs: list[dict[str, Any]] = []
    for n in [0, 1, 2, 3, 4, 6, 12, 30, 60, 210, 252, 997, 1024, 27720]:
        reqs.append({"op": "distinct_prime_factors", "n": n})
        reqs.append({"op": "count_factors", "n": n})
    for a, b in [(0, 0), (0, 6), (1, 1), (6, 12), (12, 6), (12, 18), (252, 84), (210, 30), (30, 105)]:
        reqs.append({"op": "valuation_divergence", "a": a, "b": b})
        reqs.append({"op": "cross_branch_amplitude", "a": a, "b": b})
    for a in [0, 1, 2, 4, 6, 7, 8, 12, 30, 210]:
        reqs.append({"op": "parity_sign", "a": a})
    for sl in [[], [0], [1], [6], [12, 18], [126, 84, 36], [210, 105, 70, 42, 30]]:
        reqs.append({"op": "next_slice", "slice": sl})
        reqs.append({"op": "trace_hamiltonian", "slice": sl})
        reqs.append({"op": "slice_krein_matrix", "slice": sl})
    for p, a, b in [
        (0, 1, 1),
        (1, 1, 1),
        (2, 1, 1),
        (3, 1, 1),
        (5, 1, 1),
        (6, -1, 0),
        (9, 1, 1),
        (15, 2, 1),
        (13, 1, 1),
        (17, -1, 0),
        (29, 1, 1),
        (29, 0, 0),
    ]:
        reqs.append({"op": "is_elliptic_nonsingular", "p": p, "a": a, "b": b})
    for w in base_witnesses:
        reqs.append({"op": "validate_witness", "witness": w})
    # Invalid genus-0 Hasse-Weil violation + forged fields
    ec29 = dict(base_witnesses[0])
    reqs.append({"op": "validate_witness", "witness": {**ec29, "genus": 0}})
    reqs.append({"op": "validate_witness", "witness": {**ec29, "crossed_characteristic_p": True}})
    reqs.append({"op": "validate_witness", "witness": {**ec29, "deduced_upper_bound": 51}})
    reqs.append(
        {
            "op": "validate_witness",
            "witness": {**ec29, "prime": 6, "field_size": 6, "crossed_characteristic_p": True},
        }
    )
    reqs.append({"op": "validate_witness", "witness": {**ec29, "extension_degree": 0, "field_size": 1}})
    reqs.append(
        {
            "op": "validate_witness",
            "witness": {**ec29, "branch_degree": 4, "deduced_upper_bound": 51},
        }
    )
    return reqs


def build_random_corpus(
    rng: random.Random, count_per_op: int, base_witnesses: list[dict[str, Any]]
) -> list[dict[str, Any]]:
    reqs: list[dict[str, Any]] = []
    for _ in range(count_per_op):
        reqs.append({"op": "distinct_prime_factors", "n": rng.randint(0, 5000)})
        reqs.append({"op": "count_factors", "n": rng.randint(0, 5000)})
        reqs.append({"op": "valuation_divergence", "a": rng.randint(0, 2000), "b": rng.randint(0, 2000)})
        reqs.append({"op": "parity_sign", "a": rng.randint(0, 5000)})
        reqs.append({"op": "cross_branch_amplitude", "a": rng.randint(0, 2000), "b": rng.randint(0, 2000)})
        slice_len = rng.randint(0, 6)
        sl = [rng.randint(0, 1200) for _ in range(slice_len)]
        reqs.append({"op": "next_slice", "slice": sl})
        reqs.append({"op": "trace_hamiltonian", "slice": sl})
        reqs.append({"op": "slice_krein_matrix", "slice": sl})
        reqs.append(
            {
                "op": "is_elliptic_nonsingular",
                "p": rng.randint(0, 200),
                "a": rng.randint(-50, 50),
                "b": rng.randint(-50, 50),
            }
        )
        reqs.append({"op": "validate_witness", "witness": random_witness(rng, base_witnesses)})
    return reqs


def run_batch(
    lean: JsonLineDriver, rust: JsonLineDriver, reqs: list[dict[str, Any]]
) -> list[tuple[dict[str, Any], dict[str, Any], dict[str, Any]]]:
    diffs = []
    for req in reqs:
        r_lean = lean.call(req)
        r_rust = rust.call(req)
        if r_lean != r_rust:
            diffs.append((req, r_lean, r_rust))
    return diffs


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Property-based cross-repo differential audit (tensor-sieve <-> krein)"
    )
    parser.add_argument(
        "--krein-dir",
        type=Path,
        default=Path(__file__).resolve().parent.parent.parent / "krein",
        help="Path to the companion krein repository",
    )
    parser.add_argument("--count", type=int, default=1000, help="Random inputs per paired operation")
    parser.add_argument("--seed", type=int, default=20261212, help="PRNG seed")
    args = parser.parse_args()

    ts_dir = Path(__file__).resolve().parent.parent
    krein_dir = args.krein_dir.resolve()
    fixtures_payload = json.loads((ts_dir / "data" / "fixtures.json").read_text(encoding="utf-8"))
    expected_fixtures = fixtures_payload["canonical_fixtures"]
    base_witnesses = fixtures_payload["reference_witnesses"]

    # Build Rust parity binary once before spawning drivers
    subprocess.run(
        ["cargo", "build", "--quiet", "--bin", "parity_driver"],
        cwd=str(krein_dir),
        check=True,
    )
    rust_bin = krein_dir / "target" / "debug" / "parity_driver"

    lean_cmd = ["lake", "env", "lean", "--run", "scripts/lean_parity_driver.lean"]
    lean = JsonLineDriver("lean", lean_cmd, ts_dir)
    rust = JsonLineDriver("rust", [str(rust_bin)], krein_dir)

    try:
        # Gate 1: Canonical 3-way fixture parity
        lean_fx = lean.call({"op": "canonical_fixtures"})
        rust_fx = rust.call({"op": "canonical_fixtures"})
        assert lean_fx["ok"] and rust_fx["ok"]
        assert lean_fx["value"] == expected_fixtures, "Lean canonicalFixtures != data/fixtures.json"
        assert rust_fx["value"] == expected_fixtures, "Rust CANONICAL_FIXTURES != data/fixtures.json"
        print(f"[PASS] Gate 1: 3-way canonical_fixtures parity ({len(expected_fixtures)} fixtures)")

        # Gate 2: Codec echo round-trip
        echo_probes = [
            {"n": 0, "xs": [1, 2, 3], "flag": True, "neg": -42},
            {"nested": {"id": "ec_p29", "empty": []}},
        ]
        for probe in echo_probes:
            req = {"op": "echo", "payload": probe}
            assert lean.call(req)["payload"] == probe
            assert rust.call(req)["payload"] == probe
        print(f"[PASS] Gate 2: Codec echo round-trip ({len(echo_probes)} probes x 2 drivers)")

        # Gate 3: Three-pass determinism (forward, reversed, fresh process)
        boundary = build_boundary_corpus(base_witnesses)
        fwd_lean = [lean.call(r) for r in boundary]
        rev_lean = list(reversed([lean.call(r) for r in reversed(boundary)]))
        fwd_rust = [rust.call(r) for r in boundary]
        rev_rust = list(reversed([rust.call(r) for r in reversed(boundary)]))
        assert fwd_lean == rev_lean, "Lean nondeterminism detected"
        assert fwd_rust == rev_rust, "Rust nondeterminism detected"

        rust_fresh = JsonLineDriver("rust_fresh", [str(rust_bin)], krein_dir)
        try:
            fresh_rust = [rust_fresh.call(r) for r in boundary]
            assert fwd_rust == fresh_rust, "Rust fresh-process nondeterminism detected"
        finally:
            rust_fresh.close()
        print(f"[PASS] Gate 3: Three-pass determinism ({len(boundary)} boundary inputs)")

        # Gate 4: Boundary & regression parity
        boundary_diffs = [
            (r, l, ru) for r, l, ru in zip(boundary, fwd_lean, fwd_rust) if l != ru
        ]
        if boundary_diffs:
            print(f"[FAIL] Gate 4: {len(boundary_diffs)} boundary discrepancies:")
            for req, l, ru in boundary_diffs[:5]:
                print("  REQ :", req)
                print("  LEAN:", l)
                print("  RUST:", ru)
            sys.exit(1)
        print(f"[PASS] Gate 4: Boundary & Issue #1 regression corpus ({len(boundary)} inputs, 0 diffs)")

        # Gate 5: Seeded randomized differential testing
        rng = random.Random(args.seed)
        rand_reqs = build_random_corpus(rng, args.count, base_witnesses)
        rand_diffs = run_batch(lean, rust, rand_reqs)
        if rand_diffs:
            print(f"[FAIL] Gate 5: {len(rand_diffs)}/{len(rand_reqs)} random discrepancies:")
            for req, l, ru in rand_diffs[:5]:
                print("  REQ :", req)
                print("  LEAN:", l)
                print("  RUST:", ru)
            sys.exit(1)
        print(
            f"[PASS] Gate 5: Seeded differential testing "
            f"({len(rand_reqs)} inputs = {args.count}/op x 10 ops, seed={args.seed}, 0 diffs)"
        )

        # Gate 6: Planted-mutation sensitivity checks
        for mutant in ["reverse_factors", "skip_prime_check", "flip_krein_imag"]:
            mut_rust = JsonLineDriver(f"rust_{mutant}", [str(rust_bin), "--mutate", mutant], krein_dir)
            try:
                mut_diffs = run_batch(lean, mut_rust, boundary)
            finally:
                mut_rust.close()
            if not mut_diffs:
                print(f"[FAIL] Gate 6: Harness failed to kill planted mutant '{mutant}'")
                sys.exit(1)
        print("[PASS] Gate 6: Planted-mutation sensitivity (3/3 mutants killed)")
    finally:
        lean.close()
        rust.close()

    print("\nALL DIFFERENTIAL PARITY GATES PASSED.")


if __name__ == "__main__":
    main()
