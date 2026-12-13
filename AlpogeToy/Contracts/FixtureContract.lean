import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

/-!
# Shared Fixture Contract for `AlpogeToy`

Canonical elliptic and Artin-Schreier prime-field curve fixtures matching
`krein/src/alpoge_toy/mod.rs`, `krein/web/src/alpoge_toy/types.ts`, and
`scripts/toy_field_oracle.py`, reconstructing the finite-field toy setting
from Levent Alpöge (2026, `remark.pdf`).
-/

namespace AlpogeToy.Contracts

/-- Curve families shared across Rust, Python, TypeScript, and Lean. -/
inductive CurveSpec where
  | ellipticWeierstrass (a b : Int)
  | artinSchreierQuadratic (c : Int)
  deriving Repr, DecidableEq

/-- Canonical finite-field curve fixture binding domain parameters and genus. -/
structure CurveFixture where
  id : String
  prime : Nat
  extensionDegree : Nat
  genus : Nat
  curve : CurveSpec
  deriving Repr, DecidableEq

/-- Short Weierstrass discriminant condition `4a^3 + 27b^2 ≠ 0 (mod p)` over prime `p ≥ 5`. -/
def isEllipticNonsingular (p : Nat) (a b : Int) : Bool :=
  5 ≤ p ∧ Nat.Prime p ∧ ((4 * a ^ 3 + 27 * b ^ 2) % (p : Int) != 0)

/-- Canonical finite-field curve fixture catalog (`ec_p13` through `as_p11`). -/
def canonicalFixtures : List CurveFixture :=
  [ { id := "ec_p13", prime := 13, extensionDegree := 1, genus := 1,
      curve := .ellipticWeierstrass 1 1 }
  , { id := "ec_p17_cm", prime := 17, extensionDegree := 1, genus := 1,
      curve := .ellipticWeierstrass (-1) 0 }
  , { id := "ec_p19_large_m", prime := 19, extensionDegree := 1, genus := 1,
      curve := .ellipticWeierstrass 2 1 }
  , { id := "ec_p29", prime := 29, extensionDegree := 1, genus := 1,
      curve := .ellipticWeierstrass 1 1 }
  , { id := "ec_p5_ext2", prime := 5, extensionDegree := 2, genus := 1,
      curve := .ellipticWeierstrass 1 1 }
  , { id := "as_p5", prime := 5, extensionDegree := 1, genus := 2,
      curve := .artinSchreierQuadratic 1 }
  , { id := "as_p7", prime := 7, extensionDegree := 1, genus := 3,
      curve := .artinSchreierQuadratic 1 }
  , { id := "as_p11", prime := 11, extensionDegree := 1, genus := 5,
      curve := .artinSchreierQuadratic 2 }
  ]

theorem canonical_fixtures_nonempty : canonicalFixtures ≠ [] := by
  decide

theorem ec_p13_nonsingular : isEllipticNonsingular 13 1 1 = true := by
  decide

theorem ec_p17_cm_nonsingular : isEllipticNonsingular 17 (-1) 0 = true := by
  decide

theorem ec_p19_large_m_nonsingular : isEllipticNonsingular 19 2 1 = true := by
  decide

theorem ec_p29_nonsingular : isEllipticNonsingular 29 1 1 = true := by
  decide

theorem ec_p5_ext2_nonsingular : isEllipticNonsingular 5 1 1 = true := by
  decide

theorem composite_p6_not_nonsingular : isEllipticNonsingular 6 (-1) 0 = false := by
  decide

/-- Exact soundness/completeness equivalence for `isEllipticNonsingular`. -/
theorem isEllipticNonsingular_iff (p : Nat) (a b : Int) :
    isEllipticNonsingular p a b = true ↔
      5 ≤ p ∧ Nat.Prime p ∧ (4 * a ^ 3 + 27 * b ^ 2) % (p : Int) ≠ 0 := by
  unfold isEllipticNonsingular
  simp [bne_iff_ne]

end AlpogeToy.Contracts
