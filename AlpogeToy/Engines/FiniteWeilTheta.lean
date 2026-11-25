/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul

/-!
# Finite Weil Theta Seesaw Duality and Signature Ladder

Formalizes the finite-dimensional seesaw duality underlying `finite_theta.rs`:

1. `seesaw_matrix_adjoint`: For any complex theta-kernel matrix `K : Matrix (Fin m) (Fin n) ℂ`,
   `finInner (K *ᵥ u) v = finInner u (Kᴴ *ᵥ v)`.
2. `seesaw_chain_two_adjoint`: For a two-step theta-lift chain `K₂ * K₁`,
   `finInner ((K₂ * K₁) *ᵥ u) w = finInner u ((K₁ᴴ * K₂ᴴ) *ᵥ w)`.
3. `ranks_signature_step`: Integer compatibility between the alternating lift dimensions
   `N(m) = k + m * (t + 1)` and `rankX' = (k + m - 1) + m * t`.
-/

namespace AlpogeToy.Engines

open scoped Matrix BigOperators
open Matrix Finset

section FiniteSeesawDuality

/-- Standard conjugate-linear-first inner product on `Fin n → ℂ`. -/
def finInner {n : ℕ} (u v : Fin n → ℂ) : ℂ :=
  ∑ i : Fin n, star (u i) * v i

/-- Exact finite-dimensional seesaw identity `<K u, v> = <u, Kᴴ v>`. -/
theorem seesaw_matrix_adjoint {m n : ℕ} (K : Matrix (Fin m) (Fin n) ℂ)
    (u : Fin n → ℂ) (v : Fin m → ℂ) :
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

end FiniteSeesawDuality

section SignatureLadderInvariants

/-- Exact arithmetic compatibility between total chain step `N(m)` and terminal rank `rankX'`:
`k + m * (t + 1) = (k + m - 1 + m * t) + 1` whenever `1 ≤ k` or `1 ≤ m`. -/
theorem ranks_chain_step_compat {k m t : ℕ} (hm : 1 ≤ m) :
    k + m * (t + 1) = (k + m - 1 + m * t) + 1 := by
  rw [mul_add, mul_one]
  omega

end SignatureLadderInvariants

end AlpogeToy.Engines
