/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import AlpogeToy.Contracts.FixtureContract
import Mathlib.Data.Nat.Prime.Basic

/-!
# Curve Domain Contracts and Characteristic Artifact Tags

Defines the finite-field domain wrapper `CurveDomain` and explicit `CharacteristicTag`
classifications separating universal linear-algebra / Fourier facts from characteristic-`p`
identities (`x^p = x` Frobenius invariance and Lucas hyperderivatives).
-/

namespace AlpogeToy.Contracts

/-- Classification of mathematical mechanisms used by zero-multiplicity and Fourier engines. -/
inductive CharacteristicTag where
  | universalLinearAlgebra
  | universalFourierParseval
  | charPFrobeniusIdentity
  | charPHasseBinomial
  | finiteAdditiveCharacter
  deriving Repr, DecidableEq

/-- Domain descriptor for an algebraic curve defined over a finite field `F_q` (`q = p^r`). -/
structure CurveDomain where
  prime : Nat
  extensionDegree : Nat
  genus : Nat
  deriving Repr, DecidableEq

namespace CurveDomain

/-- Field cardinality `q = p ^ r`. -/
def fieldSize (d : CurveDomain) : Nat :=
  d.prime ^ d.extensionDegree

/-- Construct a `CurveDomain` from a canonical `CurveFixture`. -/
def ofFixture (fx : CurveFixture) : CurveDomain :=
  { prime := fx.prime, extensionDegree := fx.extensionDegree, genus := fx.genus }

/-- Predicate expressing validity of a prime-power curve domain (`p` prime, `r ≥ 1`). -/
structure IsValid (d : CurveDomain) : Prop where
  prime_pos : Nat.Prime d.prime
  ext_pos : 1 ≤ d.extensionDegree

lemma fieldSize_pos {d : CurveDomain} (h : d.IsValid) : 0 < d.fieldSize :=
  Nat.pow_pos h.prime_pos.pos

lemma prime_dvd_fieldSize {d : CurveDomain} (h : d.IsValid) : d.prime ∣ d.fieldSize := by
  unfold fieldSize
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' h.ext_pos
  rw [hk, pow_succ]
  exact dvd_mul_left d.prime (d.prime ^ k)

end CurveDomain

end AlpogeToy.Contracts
