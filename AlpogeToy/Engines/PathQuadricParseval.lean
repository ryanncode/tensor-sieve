/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import AlpogeToy.FieldsAndCurves.FiniteFieldChars
import Mathlib.Algebra.Order.Chebyshev

/-!
# Path Quadric Identity `q * N = M^k + R` and Iterated Parseval Bounds

Formalizes the finite-field seed from Alpöge (`remark.pdf`, p. 3, fn. 3):

1. `alpoge_path_quadric_identity`: For any modulus `N ≥ 1`, trace weight `t : ZMod N → ℂ`,
   and chain length `k + 1` variables, summing the double exponential sum over the path quadric
   `Q(x) = ∑ i, x_i * x_{i+1}` in two orders establishes
   `N * N_quadric = (∑ x, t x) ^ (k + 1) + R_k`.
2. `harmonicTerm_eq_sum_iteratedStep`: Each `h`-harmonic term equals the sum of the `k`-fold
   iterated scaled Fourier transform `iteratedStep t h k`.
3. `harmonicTerm_norm_sq_le`: Over a prime field `[Fact (Nat.Prime p)]`, iterating Parseval `k`
   times yields `‖T_{k+1}(h)‖ ^ 2 ≤ p ^ (k + 2)` (matching `q^((vars + 1)/2)` when `‖t‖ ≤ 1`).
-/

namespace AlpogeToy.Engines

open scoped BigOperators
open Finset
open AlpogeToy.FieldsAndCurves

section PathQuadric

/-- Path quadric `Q(x) = x_0 * x_1 + x_1 * x_2 + ... + x_{k-1} * x_k` on `Fin (k + 1) → ZMod N`. -/
def pathQuadric {N : ℕ} {k : ℕ} (x : Fin (k + 1) → ZMod N) : ZMod N :=
  ∑ i : Fin k, x i.castSucc * x i.succ

@[simp]
lemma pathQuadric_zero {N : ℕ} (x : Fin 1 → ZMod N) : pathQuadric x = 0 := by
  simp [pathQuadric]

lemma pathQuadric_succ {N : ℕ} {k : ℕ} (x : Fin (k + 2) → ZMod N) :
    pathQuadric x = pathQuadric (Fin.init x) + x (Fin.last k).castSucc * x (Fin.last (k + 1)) := by
  rw [pathQuadric, Fin.sum_univ_castSucc]
  rfl

variable {N : ℕ} [NeZero N]

/-- Trace-weighted point count `N_{k+1}` on the path quadric hypersurface `Q(x) = 0`. -/
def quadricCount (t : ZMod N → ℂ) (k : ℕ) : ℂ :=
  ∑ x : Fin (k + 1) → ZMod N, if pathQuadric x = 0 then ∏ i : Fin (k + 1), t (x i) else 0

/-- Zero-mode scalar `M = ∑ x, t(x)`. -/
def zeroMode (t : ZMod N → ℂ) : ℂ :=
  ∑ x : ZMod N, t x

/-- Single `h`-frequency harmonic term `T_{k+1}(h)`. -/
noncomputable def harmonicTerm (t : ZMod N → ℂ) (k : ℕ) (h : ZMod N) : ℂ :=
  ∑ x : Fin (k + 1) → ZMod N, (∏ i : Fin (k + 1), t (x i)) * ZMod.stdAddChar (h * pathQuadric x)

/-- Nonzero harmonic remainder `R_{k+1} = ∑_{h ≠ 0} T_{k+1}(h)`. -/
noncomputable def remainderSum (t : ZMod N → ℂ) (k : ℕ) : ℂ :=
  ∑ h ∈ (Finset.univ.erase 0 : Finset (ZMod N)), harmonicTerm t k h

/-- Separating the `h = 0` mode isolates `(∑ x, t x) ^ (k + 1)`. -/
lemma harmonicTerm_zero (t : ZMod N → ℂ) (k : ℕ) :
    harmonicTerm t k 0 = (zeroMode t) ^ (k + 1) := by
  simp only [harmonicTerm, zero_mul, AddChar.map_zero_eq_one, mul_one, zeroMode]
  exact (Fintype.sum_pow (fun x : ZMod N => t x) (k + 1)).symm

/-- Alpöge's finite-field identity `N * N_{k+1} = M^(k+1) + R_{k+1}`. -/
theorem alpoge_path_quadric_identity (t : ZMod N → ℂ) (k : ℕ) :
    (N : ℂ) * quadricCount t k = (zeroMode t) ^ (k + 1) + remainderSum t k := by
  have h_geom :
      (N : ℂ) * quadricCount t k = ∑ h : ZMod N, harmonicTerm t k h := by
    rw [quadricCount, Finset.mul_sum]
    calc
      ∑ x : Fin (k + 1) → ZMod N,
          (N : ℂ) * (if pathQuadric x = 0 then ∏ i : Fin (k + 1), t (x i) else 0)
        = ∑ x : Fin (k + 1) → ZMod N,
            (∏ i : Fin (k + 1), t (x i)) * ∑ h : ZMod N, ZMod.stdAddChar (h * pathQuadric x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [stdAddChar_orthogonality]
          split_ifs with hx <;> ring
      _ = ∑ x : Fin (k + 1) → ZMod N, ∑ h : ZMod N,
            (∏ i : Fin (k + 1), t (x i)) * ZMod.stdAddChar (h * pathQuadric x) := by
          refine Finset.sum_congr rfl fun x _ => Finset.mul_sum _ _ _
      _ = ∑ h : ZMod N, harmonicTerm t k h := by
          rw [Finset.sum_comm]
          rfl
  rw [h_geom, ← Finset.add_sum_erase Finset.univ (harmonicTerm t k) (Finset.mem_univ (0 : ZMod N)),
    harmonicTerm_zero]
  rfl

end PathQuadric

section IteratedParseval

/-- Recursive `m`-step scaled Fourier operator from Alpöge (`remark.pdf`, p. 3, fn. 3). -/
noncomputable def iteratedStep (p : ℕ) [NeZero p] (t : ZMod p → ℂ) (h : ZMod p) :
    ℕ → (ZMod p → ℂ)
  | 0 => t
  | m + 1 => fun y => t y * ∑ x : ZMod p, iteratedStep p t h m x * ZMod.stdAddChar (h * x * y)

/-- Splitting `Fin (k + 2) → α` into `(Fin (k + 1) → α) × α`. -/
private def splitLastEquiv (α : Type*) (k : ℕ) : (Fin (k + 2) → α) ≃ (Fin (k + 1) → α) × α where
  toFun x := (Fin.init x, x (Fin.last (k + 1)))
  invFun p := Fin.snoc p.1 p.2
  left_inv x := Fin.snoc_init_self x
  right_inv p := by ext <;> simp

/-- Exact equivalence between the multi-variable harmonic term and summing `iteratedStep` by `y`. -/
theorem harmonicTerm_eq_sum_iteratedStep (N : ℕ) [NeZero N] (t : ZMod N → ℂ) (h : ZMod N) :
    ∀ k : ℕ,
      (fun y : ZMod N => ∑ x : Fin (k + 1) → ZMod N,
        if x (Fin.last k) = y then
          (∏ i : Fin (k + 1), t (x i)) * ZMod.stdAddChar (h * pathQuadric x)
        else 0) = iteratedStep N t h k := by
  intro k
  induction k with
  | zero =>
    ext y
    let heq : (Fin 1 → ZMod N) ≃ ZMod N := Equiv.funUnique (Fin 1) (ZMod N)
    rw [Fintype.sum_equiv heq _ (fun a => if a = y then t a else 0)]
    · simp [iteratedStep]
    · intro x
      simp [heq, pathQuadric_zero]
  | succ k ih =>
    ext y
    let e := splitLastEquiv (ZMod N) k
    rw [Fintype.sum_equiv e _
      (fun p => if p.2 = y then
        ((∏ i : Fin (k + 1), t (p.1 i)) * t p.2) *
          (ZMod.stdAddChar (h * pathQuadric p.1) * ZMod.stdAddChar (h * p.1 (Fin.last k) * p.2))
        else 0)]
    swap
    · intro x
      have hp : pathQuadric x =
          pathQuadric (Fin.init x) + x (Fin.last k).castSucc * x (Fin.last (k + 1)) :=
        pathQuadric_succ x
      have hlast : x (Fin.last k).castSucc = Fin.init x (Fin.last k) := rfl
      have hprod : (∏ i : Fin (k + 2), t (x i)) =
          (∏ i : Fin (k + 1), t (Fin.init x i)) * t (x (Fin.last (k + 1))) := by
        rw [Fin.prod_univ_castSucc]
        rfl
      simp only [e, splitLastEquiv, Equiv.coe_fn_mk]
      split_ifs with hxy
      · rw [hprod, hp, hlast, mul_add, AddChar.map_add_eq_mul, mul_assoc h]
      · rfl
    rw [Fintype.sum_prod_type]
    have h_inner :
        ∑ a : Fin (k + 1) → ZMod N, ∑ b : ZMod N,
          (if b = y then
            ((∏ i : Fin (k + 1), t (a i)) * t b) *
              (ZMod.stdAddChar (h * pathQuadric a) * ZMod.stdAddChar (h * a (Fin.last k) * b))
          else 0)
        = ∑ a : Fin (k + 1) → ZMod N,
            ((∏ i : Fin (k + 1), t (a i)) * t y) *
              (ZMod.stdAddChar (h * pathQuadric a) * ZMod.stdAddChar (h * a (Fin.last k) * y)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      simp
    rw [h_inner]
    simp only [iteratedStep]
    rw [← ih]
    have h_rhs :
        t y * ∑ x : ZMod N,
          (∑ x₁ : Fin (k + 1) → ZMod N,
            if x₁ (Fin.last k) = x then
              (∏ i : Fin (k + 1), t (x₁ i)) * ZMod.stdAddChar (h * pathQuadric x₁)
            else 0) * ZMod.stdAddChar (h * x * y)
        = ∑ x₁ : Fin (k + 1) → ZMod N,
            t y * (((∏ i : Fin (k + 1), t (x₁ i)) * ZMod.stdAddChar (h * pathQuadric x₁)) *
              ZMod.stdAddChar (h * x₁ (Fin.last k) * y)) := by
      rw [Finset.mul_sum]
      calc
        ∑ x : ZMod N, t y * ((∑ x₁ : Fin (k + 1) → ZMod N,
            if x₁ (Fin.last k) = x then
              (∏ i : Fin (k + 1), t (x₁ i)) * ZMod.stdAddChar (h * pathQuadric x₁)
            else 0) * ZMod.stdAddChar (h * x * y))
          = ∑ x : ZMod N, ∑ x₁ : Fin (k + 1) → ZMod N,
              t y * ((if x₁ (Fin.last k) = x then
                (∏ i : Fin (k + 1), t (x₁ i)) * ZMod.stdAddChar (h * pathQuadric x₁)
              else 0) * ZMod.stdAddChar (h * x * y)) := by
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
        _ = ∑ x₁ : Fin (k + 1) → ZMod N, ∑ x : ZMod N,
              if x₁ (Fin.last k) = x then
                t y * (((∏ i : Fin (k + 1), t (x₁ i)) * ZMod.stdAddChar (h * pathQuadric x₁)) *
                  ZMod.stdAddChar (h * x * y))
              else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x _ => ?_
            split_ifs <;> simp
        _ = ∑ x₁ : Fin (k + 1) → ZMod N,
              t y * (((∏ i : Fin (k + 1), t (x₁ i)) * ZMod.stdAddChar (h * pathQuadric x₁)) *
                ZMod.stdAddChar (h * x₁ (Fin.last k) * y)) := by
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            simp
    rw [h_rhs]
    refine Finset.sum_congr rfl fun x₁ _ => ?_
    ring

/-- Summing `iteratedStep` recovers `harmonicTerm`. -/
theorem harmonicTerm_eq_sum (N : ℕ) [NeZero N] (t : ZMod N → ℂ) (h : ZMod N) (k : ℕ) :
    harmonicTerm t k h = ∑ y : ZMod N, iteratedStep N t h k y := by
  have hfn := harmonicTerm_eq_sum_iteratedStep N t h k
  have hsum : ∑ y : ZMod N, (fun y : ZMod N => ∑ x : Fin (k + 1) → ZMod N,
      if x (Fin.last k) = y then
        (∏ i : Fin (k + 1), t (x i)) * ZMod.stdAddChar (h * pathQuadric x)
      else 0) y = ∑ y : ZMod N, iteratedStep N t h k y := by
    rw [hfn]
  rw [← hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- `ℓ²` norm bound across `m` iterated Parseval steps when `∀ x, ‖t x‖ ≤ 1` and `h ≠ 0`. -/
theorem iteratedStep_l2_bound (t : ZMod p → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1)
    {h : ZMod p} (hh : h ≠ 0) :
    ∀ m : ℕ, ∑ y : ZMod p, ‖iteratedStep p t h m y‖ ^ 2 ≤ (p : ℝ) ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
    calc
      ∑ y : ZMod p, ‖iteratedStep p t h 0 y‖ ^ 2
        = ∑ y : ZMod p, ‖t y‖ ^ 2 := rfl
      _ ≤ ∑ _y : ZMod p, (1 : ℝ) := by
        refine Finset.sum_le_sum fun y _ => ?_
        nlinarith [norm_nonneg (t y), ht y]
      _ = (p : ℝ) ^ (0 + 1) := by
        simp [ZMod.card]
  | succ m ih =>
    have h_ptwise : ∀ y : ZMod p,
        ‖iteratedStep p t h (m + 1) y‖ ^ 2 ≤ ‖scaledFourier p h (iteratedStep p t h m) y‖ ^ 2 := by
      intro y
      have heq : iteratedStep p t h (m + 1) y = t y * scaledFourier p h (iteratedStep p t h m) y :=
        rfl
      rw [heq, norm_mul, mul_pow]
      have ht2 : ‖t y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (t y), ht y]
      exact mul_le_of_le_one_left (sq_nonneg _) ht2
    calc
      ∑ y : ZMod p, ‖iteratedStep p t h (m + 1) y‖ ^ 2
        ≤ ∑ y : ZMod p, ‖scaledFourier p h (iteratedStep p t h m) y‖ ^ 2 :=
          Finset.sum_le_sum fun y _ => h_ptwise y
      _ = (p : ℝ) * ∑ x : ZMod p, ‖iteratedStep p t h m x‖ ^ 2 :=
          scaledFourier_norm_sq p hh (iteratedStep p t h m)
      _ ≤ (p : ℝ) * (p : ℝ) ^ (m + 1) :=
          mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg p)
      _ = (p : ℝ) ^ (m + 1 + 1) := by
          rw [← pow_succ']

/-- Iterated Parseval + Cauchy-Schwarz harmonic bound: `‖T_{k+1}(h)‖^2 ≤ p^(k+2)` for `h ≠ 0`. -/
theorem harmonicTerm_norm_sq_le (t : ZMod p → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1)
    {h : ZMod p} (hh : h ≠ 0) (k : ℕ) :
    ‖harmonicTerm t k h‖ ^ 2 ≤ (p : ℝ) ^ (k + 2) := by
  rw [harmonicTerm_eq_sum]
  have htri : ‖∑ y : ZMod p, iteratedStep p t h k y‖ ≤ ∑ y : ZMod p, ‖iteratedStep p t h k y‖ :=
    norm_sum_le _ _
  have hsq : ‖∑ y : ZMod p, iteratedStep p t h k y‖ ^ 2 ≤
      (∑ y : ZMod p, ‖iteratedStep p t h k y‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcs : (∑ y : ZMod p, ‖iteratedStep p t h k y‖) ^ 2 ≤
      (#(Finset.univ : Finset (ZMod p)) : ℝ) * ∑ y : ZMod p, ‖iteratedStep p t h k y‖ ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  simp only [Finset.card_univ, ZMod.card] at hcs
  have hl2 := iteratedStep_l2_bound p t ht hh k
  calc
    ‖∑ y : ZMod p, iteratedStep p t h k y‖ ^ 2
      ≤ (∑ y : ZMod p, ‖iteratedStep p t h k y‖) ^ 2 := hsq
    _ ≤ (p : ℝ) * ∑ y : ZMod p, ‖iteratedStep p t h k y‖ ^ 2 := hcs
    _ ≤ (p : ℝ) * (p : ℝ) ^ (k + 1) := mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg p)
    _ = (p : ℝ) ^ (k + 2) := by
        rw [← pow_succ']

end IteratedParseval

section FullRemainderAndWindow

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Full `q * N_{k+1} = M^{k+1} + R_{k+1}` Parseval remainder bound summed over all `h ≠ 0`:
`‖remainderSum t k‖ ≤ (p - 1) * √(p ^ (k + 2))`. -/
theorem remainderSum_norm_le (t : ZMod p → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1) (k : ℕ) :
    ‖remainderSum t k‖ ≤ ((p - 1 : ℕ) : ℝ) * Real.sqrt ((p : ℝ) ^ (k + 2)) := by
  unfold remainderSum
  have htri : ‖∑ h ∈ (Finset.univ.erase 0 : Finset (ZMod p)), harmonicTerm t k h‖ ≤
      ∑ h ∈ (Finset.univ.erase 0 : Finset (ZMod p)), ‖harmonicTerm t k h‖ :=
    norm_sum_le _ _
  have hterm : ∀ h ∈ (Finset.univ.erase 0 : Finset (ZMod p)),
      ‖harmonicTerm t k h‖ ≤ Real.sqrt ((p : ℝ) ^ (k + 2)) := by
    intro h hh
    have hne : h ≠ 0 := (Finset.mem_erase.mp hh).1
    exact Real.le_sqrt_of_sq_le (harmonicTerm_norm_sq_le p t ht hne k)
  have hsum_le : ∑ h ∈ (Finset.univ.erase 0 : Finset (ZMod p)), ‖harmonicTerm t k h‖ ≤
      ∑ _h ∈ (Finset.univ.erase 0 : Finset (ZMod p)), Real.sqrt ((p : ℝ) ^ (k + 2)) :=
    Finset.sum_le_sum hterm
  have hcard : #(Finset.univ.erase 0 : Finset (ZMod p)) = p - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hconst : ∑ _h ∈ (Finset.univ.erase 0 : Finset (ZMod p)), Real.sqrt ((p : ℝ) ^ (k + 2)) =
      ((p - 1 : ℕ) : ℝ) * Real.sqrt ((p : ℝ) ^ (k + 2)) := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  exact htri.trans (hsum_le.trans_eq hconst)

/-- Complete finite-field path-quadric discrepancy bound:
`‖p * quadricCount t k - (zeroMode t) ^ (k + 1)‖ ≤ (p - 1) * √(p ^ (k + 2))`. -/
theorem alpoge_path_quadric_error_bound (t : ZMod p → ℂ) (ht : ∀ x, ‖t x‖ ≤ 1) (k : ℕ) :
    ‖(p : ℂ) * quadricCount t k - (zeroMode t) ^ (k + 1)‖ ≤
      ((p - 1 : ℕ) : ℝ) * Real.sqrt ((p : ℝ) ^ (k + 2)) := by
  have hid : (p : ℂ) * quadricCount t k - (zeroMode t) ^ (k + 1) = remainderSum t k := by
    have h := alpoge_path_quadric_identity t k
    exact sub_eq_of_eq_add' h
  rw [hid]
  exact remainderSum_norm_le p t ht k

/-- Finite non-cancellation barrier: when every term `a i` over `s` is nonnegative, no single term
can hide behind opposite signs, so every `a j` is trapped below the total sum. -/
theorem nonneg_term_le_finset_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) {j : ι} (hj : j ∈ s) :
    a j ≤ ∑ i ∈ s, a i :=
  Finset.single_le_sum ha hj

/-- Finite weighted two-scale positivity window: if positive weights `w` force a weighted
average `∑ w i * (E i - X * E' i) ≤ (∑ w i) * B` over `s`, some `u ∈ s` hits `≤ B`. -/
theorem exists_window_point_le_of_weighted_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (w E E' : ι → ℝ) (X B : ℝ) (hw : ∀ i ∈ s, 0 < w i)
    (hsum : ∑ i ∈ s, w i * (E i - X * E' i) ≤ (∑ i ∈ s, w i) * B) :
    ∃ u ∈ s, E u - X * E' u ≤ B := by
  by_contra hnone
  push Not at hnone
  have hstrict : ∀ i ∈ s, w i * B < w i * (E i - X * E' i) := fun i hi =>
    mul_lt_mul_of_pos_left (hnone i hi) (hw i hi)
  have hsum_lt : ∑ i ∈ s, w i * B < ∑ i ∈ s, w i * (E i - X * E' i) :=
    Finset.sum_lt_sum_of_nonempty hs hstrict
  have hfactor : ∑ i ∈ s, w i * B = (∑ i ∈ s, w i) * B := (Finset.sum_mul s w B).symm
  linarith

/-- Complete-graph quadric `∑_{i < j} x_i * x_j`, contrasting `fn. 3`'s all-to-all Gauss-sum
reciprocity graph against the sparser nearest-neighbor `pathQuadric`. -/
def completeGraphQuadric {N : ℕ} {k : ℕ} (x : Fin (k + 1) → ZMod N) : ZMod N :=
  ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), if i < j then x i * x j else 0

/-- At two variables (`k = 1`), `completeGraphQuadric` coincides identically with `pathQuadric`. -/
theorem completeGraphQuadric_one_eq_pathQuadric {N : ℕ} (x : Fin 2 → ZMod N) :
    completeGraphQuadric x = pathQuadric x := by
  simp [completeGraphQuadric, pathQuadric, Fin.sum_univ_two]

end FullRemainderAndWindow

end AlpogeToy.Engines
