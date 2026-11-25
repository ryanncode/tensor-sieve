/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import AlpogeToy.Engines.HasseHyperderivative
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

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

/-- Local-ring Stepanov zero count matching `New.stepanov_count` in twisted-Hecke elementary
divisors: lifts of distinct residue classes of a finite local ring `W` remain unit-separated in
any commutative ring `R` via `ι : W →+* R`, forcing `E * card (ResidueField W) ≤ Φ.natDegree`. -/
theorem stepanov_local_ring_count {R W : Type*} [CommRing R] [CommRing W] [IsLocalRing W]
    [Fintype (IsLocalRing.ResidueField W)] (ι : W →+* R)
    {Φ : R[X]} (E : ℕ) (hΦ : Φ ≠ 0)
    (hzero : ∀ x : W, X ^ E ∣ Polynomial.taylor (ι x) Φ) :
    E * Fintype.card (IsLocalRing.ResidueField W) ≤ Φ.natDegree := by
  let a : IsLocalRing.ResidueField W → R := fun x =>
    ι (Function.surjInv IsLocalRing.residue_surjective x)
  have hunit : ∀ x y : IsLocalRing.ResidueField W, x ≠ y → IsUnit (a x - a y) := by
    intro x y hxy
    rw [← map_sub]
    refine IsUnit.map ι ?_
    rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_sub,
      Function.surjInv_eq IsLocalRing.residue_surjective,
      Function.surjInv_eq IsLocalRing.residue_surjective, sub_ne_zero]
    exact hxy
  have hdvd_each : ∀ x : IsLocalRing.ResidueField W, (X - C (a x)) ^ E ∣ Φ := fun x =>
    Polynomial.X_sub_C_pow_dvd_iff.mpr (hzero _)
  have hcoprime : Set.Pairwise ((Finset.univ : Finset (IsLocalRing.ResidueField W)) :
      Set (IsLocalRing.ResidueField W))
      fun x y => IsCoprime ((X - C (a x)) ^ E) ((X - C (a y)) ^ E) := by
    intro x _ y _ hxy
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (hunit x y hxy)).pow
  have hdvd_prod : (∏ x : IsLocalRing.ResidueField W, (X - C (a x)) ^ E) ∣ Φ :=
    Finset.prod_dvd_of_coprime hcoprime (fun x _ => hdvd_each x)
  have : Nontrivial R := Nontrivial.of_polynomial_ne hΦ
  classical
  have hprod_deg : ∀ s : Finset (IsLocalRing.ResidueField W),
      (∏ x ∈ s, (X - C (a x))).Monic ∧ (∏ x ∈ s, (X - C (a x))).natDegree = s.card := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | @insert x s hx ih =>
      have h_ins_card : (insert x s).card = s.card + 1 := by simp [hx]
      rw [Finset.prod_insert hx, h_ins_card]
      have hx_m : (X - C (a x)).Monic := monic_X_sub_C (a x)
      refine ⟨hx_m.mul ih.1, ?_⟩
      rw [hx_m.natDegree_mul ih.1, natDegree_X_sub_C, ih.2, add_comm]
  obtain ⟨h_monic, h_base_deg⟩ := hprod_deg Finset.univ
  have hprod_eq : (∏ x : IsLocalRing.ResidueField W, (X - C (a x))) ^ E =
      ∏ x : IsLocalRing.ResidueField W, (X - C (a x)) ^ E :=
    (Finset.prod_pow _ _ _).symm
  have h_deg : ((∏ x : IsLocalRing.ResidueField W, (X - C (a x))) ^ E).natDegree =
      E * Fintype.card (IsLocalRing.ResidueField W) := by
    rw [h_monic.natDegree_pow, h_base_deg, Finset.card_univ, mul_comm]
  by_contra hlt
  push Not at hlt
  exact (h_monic.pow E).not_dvd_of_natDegree_lt hΦ (h_deg ▸ hlt) (hprod_eq ▸ hdvd_prod)

end StepanovMultiplicityBound

end AlpogeToy.Engines
