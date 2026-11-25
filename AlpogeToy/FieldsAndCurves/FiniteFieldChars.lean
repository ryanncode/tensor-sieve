/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Normed.Field.Basic

/-!
# Finite-Field Additive Characters and Discrete Parseval Scaling

This file establishes character orthogonality and finite Parseval norm scaling for the scaled
discrete Fourier operator `(scaledFourier p h v)(y) = ∑ x, v x * ZMod.stdAddChar (h * x * y)`
used in the `AlpogeToy` reconstruction of Alpöge (`remark.pdf`, p. 3, fn. 3).
-/

namespace AlpogeToy.FieldsAndCurves

open scoped BigOperators
open Finset

section Orthogonality

variable {N : ℕ} [NeZero N]

/-- Conjugate of the standard additive character on `ZMod N` equals evaluation at `-x`. -/
lemma starRingEnd_stdAddChar (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  have h1 : ZMod.stdAddChar x * ZMod.stdAddChar (-x) = 1 := by
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have h_unit : ZMod.stdAddChar x * starRingEnd ℂ (ZMod.stdAddChar x) = 1 := by
    rw [ZMod.stdAddChar_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
    norm_num
  have h_ne : ZMod.stdAddChar x ≠ 0 := by
    rw [ZMod.stdAddChar_apply]
    exact Circle.coe_ne_zero _
  exact mul_left_cancel₀ h_ne (h_unit.trans h1.symm)

/-- Full character orthogonality over `ZMod N`: `∑ h, ψ(h * a) = if a = 0 then N else 0`. -/
theorem stdAddChar_orthogonality (a : ZMod N) :
    ∑ h : ZMod N, ZMod.stdAddChar (h * a) = if a = 0 then (N : ℂ) else 0 := by
  split_ifs with ha
  · simp [ha]
  · have h_prim : (ZMod.stdAddChar (N := N)).mulShift a ≠ 1 := by
      intro heq
      have ht : ZMod.stdAddChar a = 1 := by
        simpa [AddChar.mulShift_apply, one_mul] using congrFun (congrArg DFunLike.coe heq) 1
      have h0 : a = 0 := by
        rwa [← (ZMod.stdAddChar (N := N)).map_zero_eq_one, ZMod.injective_stdAddChar.eq_iff] at ht
      exact ha h0
    simpa [AddChar.mulShift_apply, mul_comm] using AddChar.sum_eq_zero_of_ne_one h_prim

end Orthogonality

section Parseval

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Scaled discrete Fourier step `(F_h v)(y) = ∑ x, v x * ZMod.stdAddChar (h * x * y)`. -/
noncomputable def scaledFourier (h : ZMod p) (v : ZMod p → ℂ) (y : ZMod p) : ℂ :=
  ∑ x : ZMod p, v x * ZMod.stdAddChar (h * x * y)

/-- Complex inner-product Parseval scaling on `ZMod p` for `h ≠ 0`. -/
theorem scaledFourier_inner_parseval {h : ZMod p} (hh : h ≠ 0) (v w : ZMod p → ℂ) :
    ∑ y : ZMod p, scaledFourier p h v y * starRingEnd ℂ (scaledFourier p h w y) =
      (p : ℂ) * ∑ x : ZMod p, v x * starRingEnd ℂ (w x) := by
  simp only [scaledFourier, map_sum, map_mul, starRingEnd_stdAddChar]
  calc
    ∑ y : ZMod p,
        (∑ x : ZMod p, v x * ZMod.stdAddChar (h * x * y)) *
        (∑ x' : ZMod p, starRingEnd ℂ (w x') * ZMod.stdAddChar (-(h * x' * y)))
      = ∑ y : ZMod p, ∑ x : ZMod p, ∑ x' : ZMod p,
          (v x * starRingEnd ℂ (w x')) * ZMod.stdAddChar (y * (h * (x - x'))) := by
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        have h_exp : ZMod.stdAddChar (h * x * y) * ZMod.stdAddChar (-(h * x' * y)) =
            ZMod.stdAddChar (y * (h * (x - x'))) := by
          rw [← AddChar.map_add_eq_mul]
          congr 1
          ring
        calc
          v x * ZMod.stdAddChar (h * x * y) *
              (starRingEnd ℂ (w x') * ZMod.stdAddChar (-(h * x' * y)))
            = (v x * starRingEnd ℂ (w x')) *
                (ZMod.stdAddChar (h * x * y) * ZMod.stdAddChar (-(h * x' * y))) := by ring
          _ = (v x * starRingEnd ℂ (w x')) *
                ZMod.stdAddChar (y * (h * (x - x'))) := by rw [h_exp]
    _ = ∑ x : ZMod p, ∑ x' : ZMod p,
          (v x * starRingEnd ℂ (w x')) * ∑ y : ZMod p, ZMod.stdAddChar (y * (h * (x - x'))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x : ZMod p, ∑ x' : ZMod p,
          (v x * starRingEnd ℂ (w x')) * (if x = x' then (p : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
        rw [stdAddChar_orthogonality]
        have h_iff : h * (x - x') = 0 ↔ x = x' := by
          simp [hh, sub_eq_zero]
        simp [h_iff]
    _ = (p : ℂ) * ∑ x : ZMod p, v x * starRingEnd ℂ (w x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [mul_comm (p : ℂ)]

/-- Real `ℓ²` Parseval norm scaling: `∑ y, ‖F_h v y‖^2 = p * ∑ x, ‖v x‖^2` for `h ≠ 0`. -/
theorem scaledFourier_norm_sq {h : ZMod p} (hh : h ≠ 0) (v : ZMod p → ℂ) :
    ∑ y : ZMod p, ‖scaledFourier p h v y‖ ^ 2 = (p : ℝ) * ∑ x : ZMod p, ‖v x‖ ^ 2 := by
  have hC := congrArg Complex.re (scaledFourier_inner_parseval p hh v v)
  have hL : (∑ y : ZMod p, scaledFourier p h v y * starRingEnd ℂ (scaledFourier p h v y)).re =
      ∑ y : ZMod p, ‖scaledFourier p h v y‖ ^ 2 := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hR : ((p : ℂ) * ∑ x : ZMod p, v x * starRingEnd ℂ (v x)).re =
      (p : ℝ) * ∑ x : ZMod p, ‖v x‖ ^ 2 := by
    have hp : (p : ℂ) = ((p : ℝ) : ℂ) := rfl
    rw [hp, Complex.re_ofReal_mul, Complex.re_sum]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  linarith

end Parseval

end AlpogeToy.FieldsAndCurves
