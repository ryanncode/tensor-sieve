/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import AlpogeToy.Contracts.PointCountBound
import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.ZMod.Basic

/-!
# Hasse Hyperderivatives over Characteristic `p` Without Factorial Division

Formalizes the algebraic core of the Hasse hyperderivative engine (`Engine A`):

1. `hasseDeriv_zmod_leibniz`: Leibniz product rule for `Polynomial.hasseDeriv` over `ZMod p`,
   valid for arbitrary derivation order `k` without dividing by `k!`.
2. `hasseDeriv_vanish_implies_pow_dvd`: Vanishing of `hasseDeriv k f` at `r` for all `k < m`
   implies divisibility `(X - C r) ^ m ∣ f` over any commutative ring.
3. `hasseDeriv_frobenius_pow_eq_zero`: For `1 ≤ k < p` and `[Fact (Nat.Prime p)]`,
   `hasseDeriv k (X ^ (p * j)) = 0` over `ZMod p`, whereas classical `k!` vanishes at `p ≤ k`
   (`classical_factorial_zero_of_prime_le`).
-/

namespace AlpogeToy.Engines

open Polynomial Finset Finset.Nat

section HasseLeibnizAndDivisibility

/-- Leibniz rule for Hasse hyperderivatives over `ZMod p`, avoiding `k!` division for `k ≥ p`. -/
theorem hasseDeriv_zmod_leibniz (p k : ℕ) (f g : (ZMod p)[X]) :
    hasseDeriv k (f * g) =
      ∑ ij ∈ antidiagonal k, hasseDeriv ij.1 f * hasseDeriv ij.2 g :=
  hasseDeriv_mul k f g

/-- If `(hasseDeriv k f).eval r = 0` for all `k < m`, then `(X - C r) ^ m ∣ f`. -/
theorem hasseDeriv_vanish_implies_pow_dvd {R : Type*} [CommRing R]
    (f : R[X]) (r : R) (m : ℕ)
    (h : ∀ k < m, (hasseDeriv k f).eval r = 0) :
    (X - C r) ^ m ∣ f := by
  have hsum : ((taylor r f).sum fun i a => C a * (X - C r) ^ i) = f := sum_taylor_eq f r
  rw [← hsum, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  have hcoeff_ne : (taylor r f).coeff i ≠ 0 := mem_support_iff.mp hi
  have hm_le : m ≤ i := by
    by_contra hlt
    have hi_lt : i < m := Nat.lt_of_not_le hlt
    exact hcoeff_ne (by rw [taylor_coeff]; exact h i hi_lt)
  exact dvd_mul_of_dvd_right (pow_dvd_pow (X - C r) hm_le) (C ((taylor r f).coeff i))

end HasseLeibnizAndDivisibility

section FrobeniusDerivativeAndFactorialBoundary

/-- For a prime `p` and `0 < k < p`, `((p * j).choose k : ZMod p) = 0`. -/
lemma zmod_choose_prime_mul_eq_zero {p j k : ℕ} (hp : Nat.Prime p)
    (hk_pos : 0 < k) (hk_lt : k < p) :
    (((p * j).choose k : ℕ) : ZMod p) = 0 := by
  have hk_dvd : p ∣ k * (p * j).choose k := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      rw [mul_zero, hk_eq, Nat.choose_zero_succ, mul_zero]
      exact dvd_zero p
    · have hpj_pos : 1 ≤ p * j := Nat.mul_pos hp.pos hj
      have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk_pos
      have hpj1 : p * j - 1 + 1 = p * j := Nat.sub_add_cancel hpj_pos
      have hmul := Nat.add_one_mul_choose_eq (p * j - 1) (k - 1)
      rw [hk1, hpj1] at hmul
      rw [mul_comm k _, ← hmul]
      exact dvd_mul_of_dvd_left (dvd_mul_right p j) _
  have hk_not_dvd : ¬ p ∣ k := Nat.not_dvd_of_pos_of_lt hk_pos hk_lt
  have hchoose_dvd : p ∣ (p * j).choose k := (hp.dvd_mul.mp hk_dvd).resolve_left hk_not_dvd
  exact (ZMod.natCast_eq_zero_iff _ _).mpr hchoose_dvd

/-- Over `ZMod p`, Hasse hyperderivatives of orders `1 ≤ k < p` kill Frobenius `X^(p*j)`. -/
theorem hasseDeriv_frobenius_pow_eq_zero {p : ℕ} [Fact (Nat.Prime p)] (j k : ℕ)
    (hk_pos : 0 < k) (hk_lt : k < p) :
    hasseDeriv k ((X : (ZMod p)[X]) ^ (p * j)) = 0 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial,
    zmod_choose_prime_mul_eq_zero Fact.out hk_pos hk_lt, mul_one, monomial_zero_right]

/-- Classical `1 / k!` derivatives break at characteristic `p ≤ k` because `(k! : ZMod p) = 0`. -/
theorem classical_factorial_zero_of_prime_le {p k : ℕ} [Fact (Nat.Prime p)] (hk : p ≤ k) :
    ((Nat.factorial k : ℕ) : ZMod p) = 0 := by
  exact (ZMod.natCast_eq_zero_iff _ _).mpr
    (Nat.dvd_factorial (Fact.out : Nat.Prime p).pos hk)

end FrobeniusDerivativeAndFactorialBoundary

end AlpogeToy.Engines
