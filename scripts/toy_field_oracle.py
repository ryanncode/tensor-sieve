"""Finite-field fixture oracle cross-checking AlpogeToy canonical curve testbeds.

Mirrors `krein/src/alpoge_toy/` (`mod.rs`, `field.rs`, `curves.rs`, `path_quadric.rs`)
and `tensor-sieve/AlpogeToy/`.
"""
import cmath
import math
from dataclasses import dataclass
from typing import Literal, Union


@dataclass(frozen=True)
class EllipticWeierstrass:
    a: int
    b: int
    kind: Literal["elliptic_weierstrass"] = "elliptic_weierstrass"


@dataclass(frozen=True)
class ArtinSchreierQuadratic:
    c: int
    kind: Literal["artin_schreier_quadratic"] = "artin_schreier_quadratic"


@dataclass(frozen=True)
class CurveFixture:
    id: str
    prime: int
    extension_degree: int
    genus: int
    curve: Union[EllipticWeierstrass, ArtinSchreierQuadratic]


CANONICAL_FIXTURES = [
    CurveFixture("ec_p13", 13, 1, 1, EllipticWeierstrass(1, 1)),
    CurveFixture("ec_p17_cm", 17, 1, 1, EllipticWeierstrass(-1, 0)),
    CurveFixture("ec_p19_large_m", 19, 1, 1, EllipticWeierstrass(2, 1)),
    CurveFixture("ec_p29", 29, 1, 1, EllipticWeierstrass(1, 1)),
    CurveFixture("as_p5", 5, 1, 2, ArtinSchreierQuadratic(1)),
    CurveFixture("as_p7", 7, 1, 3, ArtinSchreierQuadratic(1)),
    CurveFixture("as_p11", 11, 1, 5, ArtinSchreierQuadratic(2)),
]


def legendre(val: int, p: int) -> int:
    val %= p
    if val == 0:
        return 0
    r = pow(val, (p - 1) // 2, p)
    return 1 if r == 1 else -1


def count_projective_points_fp(fx: CurveFixture) -> tuple[int, int, list[int]]:
    """Return (projective_points N_p, deviation, trace_values) over F_p."""
    p = fx.prime
    assert fx.extension_degree == 1
    if isinstance(fx.curve, EllipticWeierstrass):
        a, b = fx.curve.a, fx.curve.b
        disc = (4 * a**3 + 27 * b**2) % p
        assert disc != 0, f"Singular curve in {fx.id}"
        t_vals = [legendre(x**3 + a * x + b, p) for x in range(p)]
        trace_m = sum(t_vals)
        return p + 1 + trace_m, trace_m, t_vals
    else:
        c = fx.curve.c
        t_vals = [(p - 1 if (x * x + c) % p == 0 else -1) for x in range(p)]
        n_aff = sum(v + 1 for v in t_vals)
        n_proj = n_aff + 1
        return n_proj, n_proj - (p + 1), t_vals


def path_quadric_sweep_fp(fx: CurveFixture, k_max: int = 8) -> list[dict]:
    """Verify q * N_k = M^k + R_k over F_p using algebraic DP and iterated Parseval."""
    p = fx.prime
    _, M, t_vals = count_projective_points_fp(fx)
    roots = [cmath.exp(2j * math.pi * a / p) for a in range(p)]
    rows = []

    # Algebraic DP: dp[last_x][sum]
    dp = [[0] * p for _ in range(p)]
    for x1 in range(p):
        dp[x1][0] = t_vals[x1]

    # Harmonic state per h in 1..p-1
    harm = {h: [complex(v) for v in t_vals] for h in range(1, p)}

    for k in range(2, k_max + 1):
        # Advance DP
        next_dp = [[0] * p for _ in range(p)]
        for px in range(p):
            for s in range(p):
                w = dp[px][s]
                if w == 0:
                    continue
                for cx in range(p):
                    tc = t_vals[cx]
                    if tc != 0:
                        next_dp[cx][(s + px * cx) % p] += w * tc
        dp = next_dp
        N_k = sum(dp[lx][0] for lx in range(p))

        # Advance Fourier transforms
        R_k = 0j
        for h in range(1, p):
            v = harm[h]
            w = [0j] * p
            for y in range(p):
                hy = (h * y) % p
                acc = sum(v[x] * roots[(hy * x) % p] for x in range(p))
                w[y] = t_vals[y] * acc
            harm[h] = w
            R_k += sum(w)

        qN = p * N_k
        Mk = M**k
        resid = abs(qN - (Mk + R_k.real))
        parseval_bound = (p - 1) * (p ** ((k + 1) / 2.0))
        rows.append(
            {
                "id": fx.id,
                "p": p,
                "k": k,
                "Mk": Mk,
                "qN": qN,
                "R": R_k.real,
                "residual": resid,
                "parseval_ratio": abs(R_k.real) / parseval_bound,
                "r_kth_root": abs(R_k.real) ** (1.0 / k) if abs(R_k.real) > 0 else 0.0,
                "parseval_kth_root": parseval_bound ** (1.0 / k),
                "sqrt_p": math.sqrt(p),
            }
        )
    return rows


def main() -> None:
    print("AlpogeToy Canonical Curve Fixtures & Path Quadric Sweep (F_p baseline)")
    print("-" * 80)
    for fx in CANONICAL_FIXTURES:
        n_proj, dev, _ = count_projective_points_fp(fx)
        weil_bound = 2.0 * fx.genus * math.sqrt(fx.prime)
        slack = weil_bound - abs(dev)
        assert slack >= -1e-9, f"Hasse-Weil bound violated on {fx.id}"
        print(
            f"{fx.id:15s}  p={fx.prime:2d}  g={fx.genus}  "
            f"N_p={n_proj:3d}  N_p-(p+1)={dev:+4d}  "
            f"2g*sqrt(p)={weil_bound:6.3f}  slack={slack:6.3f}"
        )

    print("\nPath Quadric q*N_k = M^k + R_k Verification (Elliptic Fixtures, k=2..8)")
    print("-" * 80)
    for fx in CANONICAL_FIXTURES[:4]:
        rows = path_quadric_sweep_fp(fx, k_max=8)
        for row in rows:
            assert row["residual"] < 1e-6, f"Identity failed on {row}"
            assert row["parseval_ratio"] <= 1.0 + 1e-9
        last = rows[-1]
        print(
            f"{fx.id:15s}  k={last['k']}  qN={last['qN']:10d}  M^k={last['Mk']:9d}  "
            f"ratio={last['parseval_ratio']:.4f}  |R|^(1/k)={last['r_kth_root']:.3f}  "
            f"sqrt(p)={last['sqrt_p']:.3f}"
        )


if __name__ == "__main__":
    main()
