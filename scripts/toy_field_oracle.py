"""Finite-field fixture oracle cross-checking AlpogeToy canonical curve testbeds.

Mirrors `krein/src/alpoge_toy/mod.rs` and `tensor-sieve/AlpogeToy/Contracts/FixtureContract.lean`.
"""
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


def count_projective_points_fp(fx: CurveFixture) -> tuple[int, int]:
    """Return (projective_points N_p, trace/deviation M = N_p - (p + 1)) over F_p."""
    p = fx.prime
    assert fx.extension_degree == 1
    if isinstance(fx.curve, EllipticWeierstrass):
        a, b = fx.curve.a, fx.curve.b
        disc = (4 * a**3 + 27 * b**2) % p
        assert disc != 0, f"Singular curve in {fx.id}"
        trace_m = sum(legendre(x**3 + a * x + b, p) for x in range(p))
        n_proj = p + 1 + trace_m
        return n_proj, trace_m
    else:
        c = fx.curve.c
        # Over F_p, y^p - y == 0 for every y in F_p, so affine solutions are pairs (x, y)
        # where x^2 + c == 0 (mod p), giving p affine points per F_p root of x^2 + c, plus 1 at infinity.
        roots = sum(1 for x in range(p) if (x * x + c) % p == 0)
        n_aff = roots * p
        n_proj = n_aff + 1
        return n_proj, n_proj - (p + 1)


def main() -> None:
    print("AlpogeToy Canonical Curve Fixtures (F_p baseline)")
    print("-" * 72)
    for fx in CANONICAL_FIXTURES:
        n_proj, dev = count_projective_points_fp(fx)
        weil_bound = 2.0 * fx.genus * math.sqrt(fx.prime)
        slack = weil_bound - abs(dev)
        assert slack >= -1e-9, f"Hasse-Weil bound violated on {fx.id}"
        print(
            f"{fx.id:15s}  p={fx.prime:2d}  g={fx.genus}  "
            f"N_p={n_proj:3d}  N_p-(p+1)={dev:+4d}  "
            f"2g*sqrt(p)={weil_bound:6.3f}  slack={slack:6.3f}"
        )


if __name__ == "__main__":
    main()
