/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import AlpogeToy.Engines.HasseHyperderivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Frobenius-Wronskian Linear Dependency and Stepanov Degree-Multiplicity Bound

Formalizes the universal linear-algebra and characteristic-`p` ingredients of the
Frobenius-Wronskian engine (`Engine B`):

1. `exists_nonzero_ker_of_finrank_lt`: Pure rank-nullity kernel existence whenever unknown
   parameter dimension exceeds constraint space dimension (`finrank K W < finrank K V`).
2. `frobenius_pow_prime_eq_self`: Isolated characteristic-`p` Frobenius invariance `x^p = x`
   over `ZMod p`, isolated behind `[Fact (Nat.Prime p)]`.
3. `stepanov_vanishing_card_bound`: Any nonzero polynomial `Φ : K[X]` vanishing with
   Hasse hyperderivative order `≥ m` on every `x ∈ S` satisfies `m * S.card ≤ Φ.natDegree`.
-/

namespace AlpogeToy.Engines

open Polynomial Finset

section RankNullityExistence

/-- Universal rank-nullity existence: any linear map into a strictly smaller finite-dimensional
codomain admits a nonzero kernel element. -/
theorem exists_nonzero_ker_of_finrank_lt {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (L : V →ₗ[K] W) (hdim : Module.finrank K W < Module.finrank K V) :
    ∃ v : V, v ≠ 0 ∧ L v = 0 := by
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt hdim
  rw [Submodule.ne_bot_iff] at hker
  rcases hker with ⟨v, hv_ker, hv_ne⟩
  exact ⟨v, hv_ne, LinearMap.mem_ker.mp hv_ker⟩

end RankNullityExistence

section FrobeniusArtifactIsolation

/-- Frobenius invariance `x^p = x` isolated behind `[Fact (Nat.Prime p)]` over `ZMod p`. -/
theorem frobenius_pow_prime_eq_self (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p) :
    x ^ p = x := by
  simp

end FrobeniusArtifactIsolation

section StepanovMultiplicityBound

/-- Distinct linear factors `(X - C x) ^ m` and `(X - C y) ^ m` are coprime for `x ≠ y`. -/
lemma pow_X_sub_C_isCoprime {K : Type*} [Field K] {x y : K} (hxy : x ≠ y) (m : ℕ) :
    IsCoprime ((X - C x) ^ m) ((X - C y) ^ m) := by
  refine IsCoprime.pow ?_
  have hlin : C (y - x) = (X - C x) - (X - C y) := by
    simp only [map_sub]
    ring
  refine ⟨C (y - x)⁻¹, -C (y - x)⁻¹, ?_⟩
  calc
    C (y - x)⁻¹ * (X - C x) + -C (y - x)⁻¹ * (X - C y)
        = C (y - x)⁻¹ * ((X - C x) - (X - C y)) := by ring
    _ = C (y - x)⁻¹ * C (y - x) := by rw [← hlin]
    _ = C ((y - x)⁻¹ * (y - x)) := by rw [← map_mul]
    _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hxy.symm), map_one]

/-- Fundamental Stepanov counting inequality: a nonzero polynomial `Φ : K[X]` whose Hasse
hyperderivatives of order `< m` vanish on every `x ∈ S` satisfies `m * S.card ≤ Φ.natDegree`. -/
theorem stepanov_vanishing_card_bound {K : Type*} [Field K]
    (Φ : K[X]) (hΦ : Φ ≠ 0) (S : Finset K) (m : ℕ)
    (hvanish : ∀ x ∈ S, ∀ k < m, (hasseDeriv k Φ).eval x = 0) :
    m * S.card ≤ Φ.natDegree := by
  have hdvd_each : ∀ x ∈ S, (X - C x) ^ m ∣ Φ := fun x hx =>
    hasseDeriv_vanish_implies_pow_dvd Φ x m (hvanish x hx)
  have hcoprime : Set.Pairwise (S : Set K) fun x y => IsCoprime ((X - C x) ^ m) ((X - C y) ^ m) :=
    fun x _ y _ hxy => pow_X_sub_C_isCoprime hxy m
  have hdvd_prod : (∏ x ∈ S, (X - C x) ^ m) ∣ Φ :=
    Finset.prod_dvd_of_coprime hcoprime hdvd_each
  have hdeg_le : (∏ x ∈ S, (X - C x) ^ m).natDegree ≤ Φ.natDegree :=
    natDegree_le_of_dvd hdvd_prod hΦ
  have hdeg_prod : (∏ x ∈ S, (X - C x) ^ m).natDegree = m * S.card := by
    rw [natDegree_prod _ _ (fun x _ => pow_ne_zero m (X_sub_C_ne_zero x))]
    simp [natDegree_pow, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

end StepanovMultiplicityBound

end AlpogeToy.Engines
