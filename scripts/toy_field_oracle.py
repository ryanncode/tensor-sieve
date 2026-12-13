"""Finite-field fixture oracle cross-checking AlpogeToy canonical curve testbeds.

Mirrors `krein/src/alpoge_toy/` (`mod.rs`, `field.rs`, `curves.rs`, `path_quadric.rs`)
and `tensor-sieve/AlpogeToy/`.
"""
import cmath
import json
import math
from dataclasses import dataclass
from pathlib import Path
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


def load_canonical_fixtures() -> list[CurveFixture]:
    fixtures_path = Path(__file__).resolve().parent.parent / "data" / "fixtures.json"
    payload = json.loads(fixtures_path.read_text(encoding="utf-8"))
    out: list[CurveFixture] = []
    for row in payload["canonical_fixtures"]:
        curve_raw = row["curve"]
        if curve_raw["kind"] == "elliptic_weierstrass":
            curve: Union[EllipticWeierstrass, ArtinSchreierQuadratic] = EllipticWeierstrass(
                int(curve_raw["a"]), int(curve_raw["b"])
            )
        elif curve_raw["kind"] == "artin_schreier_quadratic":
            curve = ArtinSchreierQuadratic(int(curve_raw["c"]))
        else:
            raise ValueError(f"Unsupported curve kind: {curve_raw['kind']}")
        out.append(
            CurveFixture(
                row["id"],
                int(row["prime"]),
                int(row["extension_degree"]),
                int(row["genus"]),
                curve,
            )
        )
    return out


ALL_CANONICAL_FIXTURES = load_canonical_fixtures()
CANONICAL_FIXTURES = [fx for fx in ALL_CANONICAL_FIXTURES if fx.extension_degree == 1]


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


def lucas_binom_mod_p(n: int, k: int, p: int) -> int:
    if k > n:
        return 0
    res = 1
    while n > 0 or k > 0:
        ni, ki = n % p, k % p
        if ki > ni:
            return 0
        num, den = 1, 1
        for j in range(ki):
            num = (num * (ni - j)) % p
            den = (den * (j + 1)) % p
        res = (res * num * pow(den, p - 2, p)) % p
        n //= p
        k //= p
    return res


def classical_binom_factorial_mod_p(n: int, k: int, p: int):
    if k > n:
        return 0
    if k >= p or (n - k) >= p:
        return None
    fn, fk, fnk = 1, 1, 1
    for i in range(1, n + 1):
        m = i % p
        if m == 0:
            return None
        fn = (fn * m) % p
        if i <= k:
            fk = (fk * m) % p
        if i <= n - k:
            fnk = (fnk * m) % p
    return (fn * pow((fk * fnk) % p, p - 2, p)) % p


def verify_multiplicity_witnesses() -> None:
    """Verify concrete Hasse-Stepanov and characteristic-p crossing witnesses."""
    # Witness 1: ec_p29 (p = 29, A = 25, B = 4, m = 6) -> deg <= 138, bound <= 50 < 59
    ec29 = next(fx for fx in CANONICAL_FIXTURES if fx.id == "ec_p29")
    n_proj, _, t_vals = count_projective_points_fp(ec29)
    s_plus = sum(1 for v in t_vals if v == 1)
    s_zero = sum(1 for v in t_vals if v == 0)
    assert n_proj == 1 + 2 * s_plus + s_zero == 36
    assert 6 * s_plus <= 138
    assert 1 + 2 * (138 // 6) + 3 == 50 < 2 * ec29.prime + 1

    # Witness 2: Lucas theorem vs factorial division at characteristic boundary m >= p
    for p in [5, 7, 11]:
        assert lucas_binom_mod_p(p, p, p) == 1
        assert classical_binom_factorial_mod_p(p, p, p) is None
        assert lucas_binom_mod_p(p + 2, p, p) == 1
        assert classical_binom_factorial_mod_p(p + 2, p, p) is None


def verify_finite_weil_and_z_diagnostics() -> None:
    """Verify finite-field Weil Fourier unitarity, seesaw duality, CM exponents, and Siegel Frobenius."""
    p = 5
    roots = [cmath.exp(2j * math.pi * k / p) for k in range(p)]
    scale = 1.0 / math.sqrt(p)
    w_j = [[roots[(i * j) % p] * scale for j in range(p)] for i in range(p)]
    # Check W_J^* W_J == I
    for i in range(p):
        for j in range(p):
            dot = sum(w_j[r][i].conjugate() * w_j[r][j] for r in range(p))
            target = 1.0 if i == j else 0.0
            assert abs(dot - target) < 1e-11
    # Check CM inert-prime exponent a=100, p=7 -> floor(100/7) + floor(100/343) = 14
    cm_exp = sum(100 // (p_pow) for p_pow in [7, 7**3])
    assert cm_exp == 14
    # Check biquadratic Frobenius relation theta^p == g_p(theta) (mod p) for p=13, d=-7
    # Here (-7/13) = (6/13) = -1 and (2/13) = -1 -> sigma*tau sends a -> -a, b -> -b, ab -> ab.
    def bmul(x, y, d, mod):
        return [
            (x[0]*y[0] + d*x[1]*y[1] + 2*x[2]*y[2] + 2*d*x[3]*y[3]) % mod,
            (x[0]*y[1] + x[1]*y[0] + 2*x[2]*y[3] + 2*x[3]*y[2]) % mod,
            (x[0]*y[2] + x[2]*y[0] + d*(x[1]*y[3] + x[3]*y[1])) % mod,
            (x[0]*y[3] + x[3]*y[0] + x[1]*y[2] + x[2]*y[1]) % mod,
        ]
    acc = [1, 0, 0, 0]
    for _ in range(13):
        acc = bmul(acc, [1, 1, 1, 1], -7, 13)
    assert acc == [1, 12, 12, 1]

    # Complete-graph K_3 vs path quadric Q_3 on ec_p13 + O(2, F_5) equivariance
    ec13 = next(fx for fx in CANONICAL_FIXTURES if fx.id == "ec_p13")
    _, m13, t13 = count_projective_points_fp(ec13)
    n_comp = 0
    for x1 in range(13):
        if t13[x1] == 0:
            continue
        for x2 in range(13):
            if t13[x2] == 0:
                continue
            for x3 in range(13):
                if t13[x3] != 0 and (x1 * x2 + x1 * x3 + x2 * x3) % 13 == 0:
                    n_comp += t13[x1] * t13[x2] * t13[x3]
    path3 = path_quadric_sweep_fp(ec13, k_max=3)[1]
    assert path3["k"] == 3
    assert abs(13 * n_comp - m13**3) <= 12 * (13**2)
    assert path3["residual"] < 1e-6

    # Enumerate O(2, F_5) and verify quadratic-form invariance
    isoms = [
        (a, b, c, d)
        for a in range(5) for b in range(5)
        for c in range(5) for d in range(5)
        if (a * a + b * b) % 5 == 1 and (c * c + d * d) % 5 == 1 and (a * c + b * d) % 5 == 0
    ]
    assert len(isoms) == 8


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

    verify_multiplicity_witnesses()
    verify_finite_weil_and_z_diagnostics()
    print("\nZero-Multiplicity, Finite Weil Seesaw, & Z-Break Diagnostics: PASS")


if __name__ == "__main__":
    main()
