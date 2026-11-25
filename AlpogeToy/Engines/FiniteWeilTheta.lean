/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import AlpogeToy.FieldsAndCurves.FiniteFieldChars
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul

/-!
# Finite Weil Theta Seesaw Duality, Fourier Gram Positivity, and Signature Ladder

Formalizes the finite-dimensional seesaw duality and Gram-matrix connections underlying
`finite_theta.rs` and `PathQuadricParseval.lean`:

1. `seesaw_matrix_adjoint`: For any complex theta-kernel matrix `K : Matrix (Fin m) (Fin n) ℂ`,
   `finInner (K *ᵥ u) v = finInner u (Kᴴ *ᵥ v)`.
2. `seesaw_chain_two_adjoint`: For a two-step theta-lift chain `K₂ * K₁`,
   `finInner ((K₂ * K₁) *ᵥ u) w = finInner u ((K₁ᴴ * K₂ᴴ) *ᵥ w)`.
3. `gramMatrix_isHermitian` & `gramMatrix_quadratic_nonneg`: The finite Gram matrix `Kᴴ * K` is
   Hermitian and positive semidefinite.
4. `scaledFourierMatrix_mulVec_eq` & `scaledFourierMatrix_gram_eq_scalar`: Bridges the discrete
   transfer step `scaledFourier p h` from `PathQuadricParseval` directly to matrix multiplication
   by a unitary-scaled Weil Fourier matrix (`Kᴴ * K = p • 1`).
5. `ranks_chain_step_compat`: Integer compatibility between the alternating lift dimensions
   `N(m) = k + m * (t + 1)` and `rankX' = (k + m - 1) + m * t`.
-/

namespace AlpogeToy.Engines

open scoped Matrix BigOperators
open Matrix Finset

section FiniteSeesawDuality

/-- Standard conjugate-linear-first inner product on `ι → ℂ`. -/
def finInner {ι : Type*} [Fintype ι] (u v : ι → ℂ) : ℂ :=
  ∑ i : ι, star (u i) * v i

/-- Exact finite-dimensional seesaw identity `<K u, v> = <u, Kᴴ v>`. -/
theorem seesaw_matrix_adjoint {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℂ) (u : κ → ℂ) (v : ι → ℂ) :
    finInner (K *ᵥ u) v = finInner u (Kᴴ *ᵥ v) := by
  unfold finInner
  simp only [mulVec, dotProduct, conjTranspose_apply]
  simp only [star_sum, star_mul, sum_mul, mul_sum, mul_assoc]
  rw [Finset.sum_comm]

/-- Composable two-step seesaw duality `<(K₂ * K₁) u, w> = <u, (K₁ᴴ * K₂ᴴ) w>`. -/
theorem seesaw_chain_two_adjoint {n₀ n₁ n₂ : ℕ}
    (K₁ : Matrix (Fin n₁) (Fin n₀) ℂ)
    (K₂ : Matrix (Fin n₂) (Fin n₁) ℂ)
    (u : Fin n₀ → ℂ) (w : Fin n₂ → ℂ) :
    finInner ((K₂ * K₁) *ᵥ u) w = finInner u ((K₁ᴴ * K₂ᴴ) *ᵥ w) := by
  calc
    finInner ((K₂ * K₁) *ᵥ u) w = finInner u ((K₂ * K₁)ᴴ *ᵥ w) :=
      seesaw_matrix_adjoint (K₂ * K₁) u w
    _ = finInner u ((K₁ᴴ * K₂ᴴ) *ᵥ w) := by
      rw [conjTranspose_mul]

/-- Finite Gram matrix `Kᴴ * K` associated with a theta-kernel operator `K`. -/
def gramMatrix {ι κ : Type*} [Fintype ι] (K : Matrix ι κ ℂ) : Matrix κ κ ℂ :=
  Kᴴ * K

/-- Every Gram matrix `Kᴴ * K` is Hermitian. -/
theorem gramMatrix_isHermitian {ι κ : Type*} [Fintype ι]
    (K : Matrix ι κ ℂ) :
    (gramMatrix K)ᴴ = gramMatrix K := by
  simp [gramMatrix, conjTranspose_mul]

/-- The Gram quadratic form `Re ⟨u, (Kᴴ * K) u⟩ = ∑ i, ‖(K u) i‖² ≥ 0`. -/
theorem gramMatrix_quadratic_nonneg {ι κ : Type*} [Fintype ι] [Fintype κ]
    (K : Matrix ι κ ℂ) (u : κ → ℂ) :
    0 ≤ (finInner u ((gramMatrix K) *ᵥ u)).re := by
  have heq : finInner u ((gramMatrix K) *ᵥ u) = finInner (K *ᵥ u) (K *ᵥ u) := by
    unfold gramMatrix
    rw [← Matrix.mulVec_mulVec]
    exact (seesaw_matrix_adjoint K u (K *ᵥ u)).symm
  rw [heq]
  unfold finInner
  rw [Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  change (starRingEnd ℂ ((K *ᵥ u) i) * (K *ᵥ u) i).re ≥ 0
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

end FiniteSeesawDuality

section WeilFourierBridge

open AlpogeToy.FieldsAndCurves

/-- Matrix realization on `ZMod p` of the 1D finite Weil Fourier kernel `stdAddChar (h * x * y)`. -/
noncomputable def scaledFourierMatrix (p : ℕ) [NeZero p] (h : ZMod p) :
    Matrix (ZMod p) (ZMod p) ℂ :=
  Matrix.of fun y x => ZMod.stdAddChar (h * x * y)

/-- Matrix multiplication by `scaledFourierMatrix p h` coincides with `scaledFourier p h`. -/
theorem scaledFourierMatrix_mulVec_eq (p : ℕ) [Fact (Nat.Prime p)] (h : ZMod p)
    (v : ZMod p → ℂ) (y : ZMod p) :
    ((scaledFourierMatrix p h) *ᵥ v) y = scaledFourier p h v y := by
  unfold scaledFourierMatrix scaledFourier
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- For `h ≠ 0`, `gramMatrix (scaledFourierMatrix p h) = (p : ℂ) • 1` (unitary up to `√p`). -/
theorem scaledFourierMatrix_gram_eq_scalar (p : ℕ) [Fact (Nat.Prime p)]
    {h : ZMod p} (hh : h ≠ 0) :
    gramMatrix (scaledFourierMatrix p h) = (p : ℂ) • (1 : Matrix (ZMod p) (ZMod p) ℂ) := by
  ext i j
  simp only [gramMatrix, scaledFourierMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have h_sum : ∑ k : ZMod p,
      star (ZMod.stdAddChar (h * i * k)) * ZMod.stdAddChar (h * j * k) =
      ∑ k : ZMod p, ZMod.stdAddChar (k * (h * (j - i))) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    change starRingEnd ℂ (ZMod.stdAddChar (h * i * k)) * ZMod.stdAddChar (h * j * k) =
      ZMod.stdAddChar (k * (h * (j - i)))
    rw [starRingEnd_stdAddChar, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  rw [h_sum, stdAddChar_orthogonality]
  have hiff : h * (j - i) = 0 ↔ i = j := by
    rw [mul_eq_zero, or_iff_right hh, sub_eq_zero, eq_comm]
  by_cases hij : i = j
  · subst hij
    simp
  · have hne : h * (j - i) ≠ 0 := mt hiff.mp hij
    simp [hij, hne]

end WeilFourierBridge

section SignatureLadderInvariants

/-- Exact arithmetic compatibility between total chain step `N(m)` and terminal rank `rankX'`:
`k + m * (t + 1) = (k + m - 1 + m * t) + 1` whenever `1 ≤ k` or `1 ≤ m`. -/
theorem ranks_chain_step_compat {k m t : ℕ} (hm : 1 ≤ m) :
    k + m * (t + 1) = (k + m - 1 + m * t) + 1 := by
  rw [mul_add, mul_one]
  omega

end SignatureLadderInvariants

end AlpogeToy.Engines
