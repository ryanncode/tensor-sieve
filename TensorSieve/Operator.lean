import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Reflection
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Algebra.BigOperators.Group.List.Basic
import TensorSieve.Kinematics
import TensorSieve.KreinSpace

/-!
# The Discrete Arithmetic Slice Operator and Krein Spectral Structure

This module defines the computable Hermitian coherence matrix `sliceMatrix` and
the associated finite-dimensional $J$-self-adjoint Krein operator `sliceKreinOperator`
acting on horizontal divisibility slices of the integers.

It proves without custom axioms or `sorry`:
1. Symmetry of `valuationDivergence` and conjugate symmetry of `crossBranchAmplitude`.
2. `sliceMatrix_isHermitian`: `(sliceMatrix slice).IsHermitian`.
3. `sliceKreinOperator_isJAdjoint`: `J * C = Cᴴ * J` for `C = J * H`.
4. `krein_eigenvalue_real_of_non_isotropic`: every non-isotropic eigenvector (`[v, v] ≠ 0`)
   of a $J$-self-adjoint matrix has a strictly real eigenvalue (`λ.im = 0`).
-/

namespace KinematicRiemann

open Matrix

/-- Computable helper to strictly count prime factors with multiplicity (`Ω(n)`). -/
def countFactors (n : ℕ) : ℕ :=
  if h : n > 1 then
    have h1 : 1 < n.minFac := (Nat.minFac_prime (ne_of_gt h)).one_lt
    have h2 : n / n.minFac < n := Nat.div_lt_self (Nat.lt_trans (by decide) h) h1
    1 + countFactors (n / n.minFac)
  else 0
termination_by n

/-- Computes the local topological degree `Ω(a)`. -/
def compLocalDegree (a : SemanticAddress) : ℕ :=
  countFactors a.val

/-- Recursively extracts distinct prime factors with explicit fuel. -/
def distinctPrimeFactorsFuel (fuel : ℕ) (n : ℕ) (p : ℕ) (acc : List ℕ) : List ℕ :=
  match fuel with
  | 0 => acc.reverse
  | f + 1 =>
    if n <= 1 then acc.reverse
    else if p * p > n then
      (if !acc.contains n then n :: acc else acc).reverse
    else if n % p == 0 then
      let rec remove_p (y : ℕ) (f2 : ℕ) :=
        match f2 with
        | 0 => y
        | f3 + 1 => if y % p == 0 then remove_p (y / p) f3 else y
      distinctPrimeFactorsFuel f (remove_p n f) (p + 1) (if !acc.contains p then p :: acc else acc)
    else
      distinctPrimeFactorsFuel f n (p + 1) acc

/-- Computes distinct prime factors of `n` in ascending order, matching `krein`. -/
def distinctPrimeFactors (n : ℕ) : List ℕ :=
  distinctPrimeFactorsFuel n n 2 []

private lemma distinctPrimeFactorsFuel_remove_p_dvd (p : ℕ) :
    ∀ (f2 y : ℕ), distinctPrimeFactorsFuel.remove_p p y f2 ∣ y := by
  intro f2
  induction f2 with
  | zero => intro y; exact dvd_refl y
  | succ f3 ih =>
    intro y
    unfold distinctPrimeFactorsFuel.remove_p
    split_ifs with h
    · have hdiv : p ∣ y := Nat.dvd_of_mod_eq_zero (by simpa using h)
      exact dvd_trans (ih (y / p)) (Nat.div_dvd_of_dvd hdiv)
    · exact dvd_refl y

private lemma distinctPrimeFactorsFuel_remove_p_pos (p : ℕ) (hp : 2 ≤ p) :
    ∀ (f2 y : ℕ), 0 < y → 0 < distinctPrimeFactorsFuel.remove_p p y f2 := by
  intro f2
  induction f2 with
  | zero => intro y hy; exact hy
  | succ f3 ih =>
    intro y hy
    unfold distinctPrimeFactorsFuel.remove_p
    split_ifs with h
    · have hdiv : p ∣ y := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hpos : 0 < y / p := Nat.div_pos (Nat.le_of_dvd hy hdiv) (by omega)
      exact ih (y / p) hpos
    · exact hy

private lemma distinctPrimeFactorsFuel_remove_p_le (p : ℕ) :
    ∀ (f2 y : ℕ), distinctPrimeFactorsFuel.remove_p p y f2 ≤ y := by
  intro f2
  induction f2 with
  | zero => intro y; exact le_rfl
  | succ f3 ih =>
    intro y
    unfold distinctPrimeFactorsFuel.remove_p
    split_ifs with h
    · exact le_trans (ih (y / p)) (Nat.div_le_self y p)
    · exact le_rfl

private lemma distinctPrimeFactorsFuel_remove_p_not_dvd (p : ℕ) (hp : 2 ≤ p) :
    ∀ (f2 y : ℕ), 0 < y → y < p * (f2 + 1) →
      ¬ (p ∣ distinctPrimeFactorsFuel.remove_p p y f2) := by
  intro f2
  induction f2 with
  | zero =>
    intro y hy hlt hdvd
    unfold distinctPrimeFactorsFuel.remove_p at hdvd
    have hle : p ≤ y := Nat.le_of_dvd hy hdvd
    omega
  | succ f3 ih =>
    intro y hy hlt
    unfold distinctPrimeFactorsFuel.remove_p
    split_ifs with h
    · have hdiv : p ∣ y := Nat.dvd_of_mod_eq_zero (by simpa using h)
      have hpos : 0 < y / p := Nat.div_pos (Nat.le_of_dvd hy hdiv) (by omega)
      have hquot : y / p < f3 + 2 := by
        have hmul := Nat.mul_div_cancel' hdiv
        nlinarith
      have hquot_lt : y / p < p * (f3 + 1) := by
        cases f3 with
        | zero =>
          have hmul := Nat.mul_div_cancel' hdiv
          have h1 : y / p = 1 := by nlinarith
          omega
        | succ k => nlinarith
      exact ih (y / p) hpos hquot_lt
    · intro hdvd
      have hmod : y % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
      simp [hmod] at h

private lemma distinctPrimeFactorsFuel_remove_p_prime_dvd_iff (p q : ℕ)
    (hp : p.Prime) (hq : q.Prime) (hqp : q ≠ p) :
    ∀ (f2 y : ℕ), q ∣ distinctPrimeFactorsFuel.remove_p p y f2 ↔ q ∣ y := by
  intro f2
  induction f2 with
  | zero => intro y; rfl
  | succ f3 ih =>
    intro y
    unfold distinctPrimeFactorsFuel.remove_p
    split_ifs with h
    · rw [ih (y / p)]
      have hdiv : p ∣ y := Nat.dvd_of_mod_eq_zero (by simpa using h)
      constructor
      · intro hqdiv; exact dvd_trans hqdiv (Nat.div_dvd_of_dvd hdiv)
      · intro hqy
        have hmul : p * (y / p) = y := Nat.mul_div_cancel' hdiv
        have hqmul : q ∣ p * (y / p) := by rwa [hmul]
        rcases hq.dvd_mul.mp hqmul with hqp_dvd | hqy'
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp_dvd) hqp
        · exact hqy'
    · rfl

private lemma distinctPrimeFactorsFuel_spec :
    ∀ (fuel n p : ℕ) (acc : List ℕ),
      2 ≤ p →
      (∀ d, 2 ≤ d → d < p → ¬(d ∣ n)) →
      (n ≤ 1 ∨ n + 2 ≤ fuel + p) →
      acc.Pairwise (· > ·) →
      (∀ q ∈ acc, q < p) →
      (distinctPrimeFactorsFuel fuel n p acc).Pairwise (· < ·) ∧
      (∀ q, q ∈ distinctPrimeFactorsFuel fuel n p acc ↔
        q ∈ acc ∨ (n ≠ 0 ∧ q.Prime ∧ q ∣ n)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n p acc hp hmin hfuel hacc hlt
    unfold distinctPrimeFactorsFuel
    have hle1 : n ≤ 1 := by
      rcases hfuel with h1 | h2
      · exact h1
      · by_cases hn : n ≤ 1
        · exact hn
        · exfalso
          have hgt1 : 1 < n := by omega
          have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
          have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
          have hmf_ge_p : p ≤ n.minFac := by
            by_contra hlt_p
            push Not at hlt_p
            exact hmin n.minFac hmf_prime.two_le hlt_p hmf_dvd
          have hmf_le_n : n.minFac ≤ n := Nat.minFac_le (by omega)
          omega
    constructor
    · exact List.pairwise_reverse.mpr hacc
    · intro q
      rw [List.mem_reverse]
      constructor
      · intro hq; exact Or.inl hq
      · intro hq
        rcases hq with hq | ⟨hn0, hqp, hqdvd⟩
        · exact hq
        · exfalso
          have hn1 : n = 1 := by omega
          subst hn1
          exact hqp.not_dvd_one hqdvd
  | succ f ih =>
    intro n p acc hp hmin hfuel hacc hlt
    unfold distinctPrimeFactorsFuel
    by_cases hn1 : n ≤ 1
    · simp only [hn1, ↓reduceIte]
      constructor
      · exact List.pairwise_reverse.mpr hacc
      · intro q
        rw [List.mem_reverse]
        constructor
        · intro hq; exact Or.inl hq
        · intro hq
          rcases hq with hq | ⟨hn0, hqp, hqdvd⟩
          · exact hq
          · exfalso
            have hn_eq : n = 1 := by omega
            subst hn_eq
            exact hqp.not_dvd_one hqdvd
    · simp only [hn1, ↓reduceIte]
      have hn_gt1 : 1 < n := by omega
      have hn_ne0 : n ≠ 0 := by omega
      have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmf_ge_p : p ≤ n.minFac := by
        by_contra hlt_p
        push Not at hlt_p
        exact hmin n.minFac hmf_prime.two_le hlt_p hmf_dvd
      have hmf_le_n : n.minFac ≤ n := Nat.minFac_le (by omega)
      have hn_ge_p : p ≤ n := le_trans hmf_ge_p hmf_le_n
      by_cases hsq : p * p > n
      · simp only [hsq, ↓reduceIte]
        have hn_prime : n.Prime := by
          by_contra hnp
          have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
          have hpp : p * p ≤ n.minFac ^ 2 := by
            rw [sq]
            exact Nat.mul_le_mul hmf_ge_p hmf_ge_p
          omega
        have hn_not_mem : n ∉ acc := fun hmem => by
          have := hlt n hmem
          omega
        have hcontains : acc.contains n = false := by
          simp [List.contains_eq_mem, hn_not_mem]
        simp only [hcontains, Bool.not_false, ↓reduceIte]
        constructor
        · apply List.pairwise_reverse.mpr
          exact List.pairwise_cons.mpr ⟨fun q hq => by have := hlt q hq; omega, hacc⟩
        · intro q
          rw [List.mem_reverse, List.mem_cons]
          constructor
          · rintro (rfl | hq)
            · exact Or.inr ⟨hn_ne0, hn_prime, dvd_refl _⟩
            · exact Or.inl hq
          · rintro (hq | ⟨_, hqp, hqdvd⟩)
            · exact Or.inr hq
            · left
              exact (Nat.prime_dvd_prime_iff_eq hqp hn_prime).mp hqdvd
      · simp only [hsq, ↓reduceIte]
        have hsq_le : p * p ≤ n := by omega
        by_cases hmod : (n % p == 0) = true
        · simp only [hmod, ↓reduceIte]
          have hp_dvd : p ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
          have hp_prime : p.Prime := by
            rw [Nat.prime_def_lt]
            refine ⟨hp, fun d hdl hdvd => ?_⟩
            by_cases hd2 : 2 ≤ d
            · exact absurd (dvd_trans hdvd hp_dvd) (hmin d hd2 hdl)
            · have hd0 : d ≠ 0 := fun h0 => by rw [h0, zero_dvd_iff] at hdvd; omega
              omega
          have hp_not_mem : p ∉ acc := fun hmem => by
            have := hlt p hmem
            omega
          have hcontains : acc.contains p = false := by
            simp [List.contains_eq_mem, hp_not_mem]
          simp only [hcontains, Bool.not_false, ↓reduceIte]
          set n' := distinctPrimeFactorsFuel.remove_p p n f
          have hf_ge : n + 2 ≤ (f + 1) + p := by
            rcases hfuel with h1 | h2
            · omega
            · exact h2
          have hn_lt_pf : n < p * (f + 1) := by nlinarith
          have hn'_pos : 0 < n' := distinctPrimeFactorsFuel_remove_p_pos p hp f n (by omega)
          have hn'_le : n' ≤ n := distinctPrimeFactorsFuel_remove_p_le p f n
          have hn'_dvd : n' ∣ n := distinctPrimeFactorsFuel_remove_p_dvd p f n
          have hp_not_dvd_n' : ¬(p ∣ n') :=
            distinctPrimeFactorsFuel_remove_p_not_dvd p hp f n (by omega) hn_lt_pf
          have hmin' : ∀ d, 2 ≤ d → d < p + 1 → ¬(d ∣ n') := by
            intro d hd2 hdl hd_dvd
            by_cases hdp : d = p
            · subst hdp; exact hp_not_dvd_n' hd_dvd
            · exact hmin d hd2 (by omega) (dvd_trans hd_dvd hn'_dvd)
          have hfuel' : n' ≤ 1 ∨ n' + 2 ≤ f + (p + 1) := Or.inr (by omega)
          have hacc' : (p :: acc).Pairwise (· > ·) :=
            List.pairwise_cons.mpr ⟨fun q hq => by have := hlt q hq; omega, hacc⟩
          have hlt' : ∀ q ∈ p :: acc, q < p + 1 := by
            intro q hq
            rcases List.mem_cons.mp hq with rfl | hq'
            · omega
            · have := hlt q hq'; omega
          obtain ⟨hsort, hmem⟩ := ih n' (p + 1) (p :: acc) (by omega) hmin' hfuel' hacc' hlt'
          refine ⟨hsort, fun q => ?_⟩
          rw [hmem, List.mem_cons]
          constructor
          · rintro ((rfl | hq) | ⟨_, hqp, hqdvd⟩)
            · exact Or.inr ⟨hn_ne0, hp_prime, hp_dvd⟩
            · exact Or.inl hq
            · exact Or.inr ⟨hn_ne0, hqp, dvd_trans hqdvd hn'_dvd⟩
          · rintro (hq | ⟨_, hqp, hqdvd⟩)
            · exact Or.inl (Or.inr hq)
            · by_cases hqp_eq : q = p
              · exact Or.inl (Or.inl hqp_eq)
              · refine Or.inr ⟨by omega, hqp, ?_⟩
                exact (distinctPrimeFactorsFuel_remove_p_prime_dvd_iff
                  p q hp_prime hqp hqp_eq f n).mpr hqdvd
        · simp only [hmod, Bool.false_eq_true, ↓reduceIte]
          have hp_not_dvd : ¬(p ∣ n) := by
            intro hdvd
            have h0 : n % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
            simp [h0] at hmod
          have hmin' : ∀ d, 2 ≤ d → d < p + 1 → ¬(d ∣ n) := by
            intro d hd2 hdl hd_dvd
            by_cases hdp : d = p
            · subst hdp; exact hp_not_dvd hd_dvd
            · exact hmin d hd2 (by omega) hd_dvd
          have hfuel' : n ≤ 1 ∨ n + 2 ≤ f + (p + 1) := by
            rcases hfuel with h1 | h2
            · exact Or.inl h1
            · exact Or.inr (by omega)
          have hlt' : ∀ q ∈ acc, q < p + 1 := fun q hq => by have := hlt q hq; omega
          exact ih n (p + 1) acc (by omega) hmin' hfuel' hacc hlt'

/-- `distinctPrimeFactors n` is strictly increasing. -/
theorem distinctPrimeFactors_sorted_lt (n : ℕ) :
    (distinctPrimeFactors n).Pairwise (· < ·) := by
  unfold distinctPrimeFactors
  exact (distinctPrimeFactorsFuel_spec n n 2 [] (by omega) (fun _ h1 h2 => by omega)
    (Or.inr (by omega)) List.Pairwise.nil (fun _ h => by simp at h)).1

/-- `distinctPrimeFactors n` contains no duplicates. -/
theorem distinctPrimeFactors_nodup (n : ℕ) :
    (distinctPrimeFactors n).Nodup :=
  (distinctPrimeFactors_sorted_lt n).imp (fun h => ne_of_lt h)

/-- Membership specification for `distinctPrimeFactors n`: exact prime divisors of `n`. -/
theorem mem_distinctPrimeFactors_iff (n p : ℕ) :
    p ∈ distinctPrimeFactors n ↔ n ≠ 0 ∧ p.Prime ∧ p ∣ n := by
  unfold distinctPrimeFactors
  have h := (distinctPrimeFactorsFuel_spec n n 2 [] (by omega) (fun _ h1 h2 => by omega)
    (Or.inr (by omega)) List.Pairwise.nil (fun _ h => by simp at h)).2 p
  simpa using h

/-- Computes the exponent of `p` in the prime factorization of `n`. -/
def pAdicValuation (n p : ℕ) : ℕ :=
  if h : p > 1 ∧ n > 0 then
    if n % p == 0 then
      have : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero
        (fun h0 => by rw [h0] at h; exact Nat.lt_irrefl 0 h.2)) h.1
      1 + pAdicValuation (n / p) p
    else 0
  else 0
termination_by n

/-- Computes the L1-norm divergence between two numbers based on their `p`-adic valuations. -/
def valuationDivergence (a b : ℕ) : ℕ :=
  let primesA := distinctPrimeFactors a
  let primesB := distinctPrimeFactors b
  let allPrimes := (primesA ++ primesB).dedup
  allPrimes.foldl (fun acc p =>
    let va := pAdicValuation a p
    let vb := pAdicValuation b p
    acc + (if va > vb then va - vb else vb - va)
  ) 0

private lemma foldl_add_nat_eq_sum (l : List ℕ) (f : ℕ → ℕ) (init : ℕ) :
    l.foldl (fun acc p => acc + f p) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f hd)]
    omega

/-- `valuationDivergence` is symmetric: `valuationDivergence a b = valuationDivergence b a`. -/
theorem valuationDivergence_comm (a b : ℕ) :
    valuationDivergence a b = valuationDivergence b a := by
  unfold valuationDivergence
  dsimp only
  set l1 := (distinctPrimeFactors a ++ distinctPrimeFactors b).dedup
  set l2 := (distinctPrimeFactors b ++ distinctPrimeFactors a).dedup
  set f : ℕ → ℕ := fun p =>
    let va := pAdicValuation a p
    let vb := pAdicValuation b p
    if va > vb then va - vb else vb - va
  set g : ℕ → ℕ := fun p =>
    let vb := pAdicValuation b p
    let va := pAdicValuation a p
    if vb > va then vb - va else va - vb
  have hfg : f = g := by
    funext p
    dsimp only [f, g]
    split_ifs <;> omega
  have hperm : l1.Perm l2 := by
    rw [List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)]
    intro x
    simp only [List.mem_dedup, List.mem_append]
    exact Or.comm
  rw [foldl_add_nat_eq_sum l1 f 0, foldl_add_nat_eq_sum l2 g 0, hfg]
  simp only [Nat.zero_add]
  exact (hperm.map g).sum_eq

/-- Greatest common divisor as shared structural depth between two nodes. -/
def sharedSemanticRoot (a b : ℕ) : ℕ := Nat.gcd a b

theorem sharedSemanticRoot_comm (a b : ℕ) :
    sharedSemanticRoot a b = sharedSemanticRoot b a :=
  Nat.gcd_comm a b

/-- Computable 2D Krein coordinate system over `ℤ`. -/
def KreinCoord := ℤ × ℤ

/-- Involutive `J` operator swapping positive and negative subspaces. -/
def KreinJ (v : KreinCoord) : KreinCoord := (v.2, v.1)

/-- Indefinite bilinear metric `[x, y] = x₁y₁ - x₂y₂`. -/
def KreinBilin (u v : KreinCoord) : ℤ := u.1 * v.1 - u.2 * v.2

/-- Maps a natural number to its Krein parity unit vector via `Ω(n) mod 2`. -/
def addressToKreinUnit (n : ℕ) : KreinCoord :=
  if h : n > 1 then
    have h1 : 1 < n.minFac := (Nat.minFac_prime (ne_of_gt h)).one_lt
    have h2 : n / n.minFac < n := Nat.div_lt_self (Nat.lt_trans (by decide) h) h1
    let parent_vec := addressToKreinUnit (n / n.minFac)
    KreinJ parent_vec
  else
    (1, 0)
termination_by n

/-- Scales a Krein coordinate vector by an integer weight. -/
def KreinScalarMul (c : ℤ) (v : KreinCoord) : KreinCoord :=
  (c * v.1, c * v.2)

theorem addressToKreinUnit_cases (n : ℕ) :
    addressToKreinUnit n = (1, 0) ∨ addressToKreinUnit n = (0, 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold addressToKreinUnit
    split_ifs with h
    · have h1 : 1 < n.minFac := (Nat.minFac_prime (ne_of_gt h)).one_lt
      have h2 : n / n.minFac < n := Nat.div_lt_self (Nat.lt_trans (by decide) h) h1
      rcases ih (n / n.minFac) h2 with hp | hp
      · right; simp [KreinJ, hp]
      · left; simp [KreinJ, hp]
    · left; rfl

/-- Complex parity sign `±1` associated with node `a`, matching `krein/src/lib.rs`. -/
def paritySign (a : ℕ) : ℂ :=
  ((KreinBilin (addressToKreinUnit a) (1, 1) : ℤ) : ℂ)

/-- Computable integer parity sign `±1` associated with node `a`. -/
def paritySignInt (a : ℕ) : ℤ :=
  KreinBilin (addressToKreinUnit a) (1, 1)

/-- Equivalence tying `paritySign` directly to computable `paritySignInt`. -/
theorem paritySign_eq_intCast (a : ℕ) :
    paritySign a = (paritySignInt a : ℂ) :=
  rfl

theorem paritySign_eq_one_or_neg_one (a : ℕ) :
    paritySign a = 1 ∨ paritySign a = -1 := by
  unfold paritySign KreinBilin
  rcases addressToKreinUnit_cases a with h | h <;> rw [h] <;> simp

theorem paritySign_mul_self (a : ℕ) : paritySign a * paritySign a = 1 := by
  rcases paritySign_eq_one_or_neg_one a with h | h <;> rw [h] <;> ring

theorem star_paritySign (a : ℕ) : star (paritySign a) = paritySign a := by
  rcases paritySign_eq_one_or_neg_one a with h | h <;> rw [h] <;> simp

/--
The Hermitian coherence amplitude between nodes `a` and `b`.
The real part is symmetric in `(a, b)` and the imaginary part is antisymmetric,
breaking time-reversal symmetry while guaranteeing exact Hermiticity.
-/
def crossBranchAmplitude (a b : ℕ) : ℂ :=
  let g := sharedSemanticRoot a b
  let w := countFactors g
  let unitG := addressToKreinUnit g
  let basis : KreinCoord := (1, 1)
  if a == b then
    let vecG := KreinScalarMul (w : ℤ) unitG
    let realPart := KreinBilin vecG basis
    Complex.mk (realPart : ℝ) 0
  else
    let dist := valuationDivergence a b
    if dist > w then
      Complex.mk 0 0
    else
      let vecG := KreinScalarMul ((w - dist) : ℤ) unitG
      let realPart := KreinBilin vecG basis
      let distR := (dist : ℝ)
      let imag := if a > b then distR else -distR
      Complex.mk (realPart : ℝ) imag

/-- Computable integer-exact pair `(re, im)` for `crossBranchAmplitude a b`. -/
def crossBranchAmplitudeInt (a b : ℕ) : ℤ × ℤ :=
  let g := sharedSemanticRoot a b
  let w := countFactors g
  let unitG := addressToKreinUnit g
  let basis : KreinCoord := (1, 1)
  if a == b then
    (KreinBilin (KreinScalarMul (w : ℤ) unitG) basis, 0)
  else
    let dist := valuationDivergence a b
    if dist > w then
      (0, 0)
    else
      let vecG := KreinScalarMul ((w - dist) : ℤ) unitG
      let realPart := KreinBilin vecG basis
      let imag := if a > b then (dist : ℤ) else -(dist : ℤ)
      (realPart, imag)

/-- Equivalence tying `crossBranchAmplitude` directly to computable `crossBranchAmplitudeInt`. -/
theorem crossBranchAmplitude_eq_intCast (a b : ℕ) :
    crossBranchAmplitude a b =
      ⟨((crossBranchAmplitudeInt a b).1 : ℝ), ((crossBranchAmplitudeInt a b).2 : ℝ)⟩ := by
  unfold crossBranchAmplitude crossBranchAmplitudeInt
  by_cases hab : (a == b) = true
  · simp only [hab, ↓reduceIte, Int.cast_zero]
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp

/-- Conjugate symmetry of `crossBranchAmplitude`. -/
theorem crossBranchAmplitude_conj_symm (a b : ℕ) :
    star (crossBranchAmplitude b a) = crossBranchAmplitude a b := by
  unfold crossBranchAmplitude
  by_cases hab : a = b
  · subst hab
    simp only [beq_self_eq_true, ↓reduceIte]
    apply Complex.ext <;> simp
  · have hba : b ≠ a := Ne.symm hab
    have h1 : (a == b) = false := beq_false_of_ne hab
    have h2 : (b == a) = false := beq_false_of_ne hba
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
    rw [sharedSemanticRoot_comm b a, valuationDivergence_comm b a]
    by_cases hd : valuationDivergence a b > countFactors (sharedSemanticRoot a b)
    · simp only [hd, ↓reduceIte]
      apply Complex.ext <;> simp
    · simp only [hd, ↓reduceIte]
      by_cases hgt : a > b
      · have hnot : ¬ (b > a) := by omega
        apply Complex.ext <;> simp [hgt, hnot]
      · have hgt' : b > a := by omega
        apply Complex.ext <;> simp [hgt, hgt']

/-- Formal Hermitian coherence matrix `H` on a horizontal slice. -/
def sliceMatrix (slice : List ℕ) : Matrix (Fin slice.length) (Fin slice.length) ℂ :=
  Matrix.of fun i j =>
    crossBranchAmplitude (slice.get ⟨i.val, i.isLt⟩) (slice.get ⟨j.val, j.isLt⟩)

/-- `sliceMatrix slice` is strictly Hermitian (`Hᴴ = H`). -/
theorem sliceMatrix_isHermitian (slice : List ℕ) :
    (sliceMatrix slice).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, sliceMatrix, Matrix.of_apply]
  exact crossBranchAmplitude_conj_symm _ _

/-- Fundamental diagonal Krein symmetry matrix `J = diag(paritySign(a_i))` on a slice. -/
def sliceJ (slice : List ℕ) : Matrix (Fin slice.length) (Fin slice.length) ℂ :=
  Matrix.diagonal (fun i => paritySign (slice.get ⟨i.val, i.isLt⟩))

/-- `J² = I` on every horizontal slice. -/
theorem sliceJ_sq (slice : List ℕ) : sliceJ slice * sliceJ slice = 1 := by
  unfold sliceJ
  rw [Matrix.diagonal_mul_diagonal]
  have h : (fun i : Fin slice.length =>
      paritySign (slice.get ⟨i.val, i.isLt⟩) * paritySign (slice.get ⟨i.val, i.isLt⟩)) =
      fun _ => (1 : ℂ) := by
    funext i
    exact paritySign_mul_self _
  rw [h, Matrix.diagonal_one]

/-- `Jᴴ = J` on every horizontal slice. -/
theorem sliceJ_isHermitian (slice : List ℕ) : (sliceJ slice).IsHermitian := by
  unfold sliceJ
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  by_cases h : i = j
  · subst h; simp [star_paritySign]
  · have h' : j ≠ i := Ne.symm h
    simp [h, h']

/--
The concrete finite-dimensional Krein slice operator `C = J * H`,
matching the exact matrix diagonalized in `krein/src/lib.rs`.
-/
def sliceKreinOperator (slice : List ℕ) : Matrix (Fin slice.length) (Fin slice.length) ℂ :=
  sliceJ slice * sliceMatrix slice

/-- Linear map realization of `sliceKreinOperator` acting on `Fin slice.length → ℂ`. -/
def sliceKreinLinearMap (slice : List ℕ) :
    (Fin slice.length → ℂ) →ₗ[ℂ] (Fin slice.length → ℂ) :=
  Matrix.mulVecLin (sliceKreinOperator slice)

/-- Entry `(i, j)` of `sliceKreinOperator slice` in exact integer coordinates. -/
theorem sliceKreinOperator_entry_eq_intCast (slice : List ℕ) (i j : Fin slice.length) :
    sliceKreinOperator slice i j =
      ⟨((paritySignInt slice[i] * (crossBranchAmplitudeInt slice[i] slice[j]).1 : ℤ) : ℝ),
       ((paritySignInt slice[i] * (crossBranchAmplitudeInt slice[i] slice[j]).2 : ℤ) : ℝ)⟩ := by
  unfold sliceKreinOperator sliceJ sliceMatrix
  rw [Matrix.diagonal_mul]
  simp only [Matrix.of_apply, Fin.eta, List.get_eq_getElem]
  rw [paritySign_eq_intCast, crossBranchAmplitude_eq_intCast]
  apply Complex.ext <;> simp [Int.cast_mul]

/-- `C = J * H` is strictly $J$-self-adjoint: `J * C = Cᴴ * J`. -/
theorem sliceKreinOperator_isJAdjoint (slice : List ℕ) :
    sliceJ slice * sliceKreinOperator slice = (sliceKreinOperator slice)ᴴ * sliceJ slice := by
  unfold sliceKreinOperator
  rw [← Matrix.mul_assoc, sliceJ_sq, Matrix.one_mul]
  rw [Matrix.conjTranspose_mul, (sliceMatrix_isHermitian slice).eq, (sliceJ_isHermitian slice).eq,
    Matrix.mul_assoc, sliceJ_sq, Matrix.mul_one]

/--
Finite-dimensional Krein Spectral Reality Theorem:
If `J` is Hermitian, `C` is `J`-self-adjoint (`J * C = Cᴴ * J`), and `C *ᵥ v = lam • v`
with non-zero Krein inner product `[v, v]_J = ⟪v, J v⟫ ≠ 0`, then `lam` is strictly real.
Equivalently, complex conjugate eigenvalue pairs can arise ONLY on neutral/isotropic
eigenvectors (`[v, v]_J = 0`).
-/
theorem krein_eigenvalue_real_of_non_isotropic {n : ℕ}
    (J C : Matrix (Fin n) (Fin n) ℂ)
    (hJC : J * C = Cᴴ * J)
    (v : Fin n → ℂ) (lam : ℂ)
    (heig : C *ᵥ v = lam • v)
    (hnoniso : dotProduct (star v) (J *ᵥ v) ≠ 0) :
    lam.im = 0 := by
  have h1 : dotProduct (star v) (J *ᵥ (C *ᵥ v)) = lam * dotProduct (star v) (J *ᵥ v) := by
    rw [heig, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : dotProduct (star v) (J *ᵥ (C *ᵥ v)) = star lam * dotProduct (star v) (J *ᵥ v) := by
    rw [Matrix.mulVec_mulVec, hJC, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star, heig]
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul', dotProduct,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h3 : (lam - star lam) * dotProduct (star v) (J *ᵥ v) = 0 := by
    linear_combination h1.symm.trans h2
  have h4 : lam - star lam = 0 := (mul_eq_zero.mp h3).resolve_right hnoniso
  have h5 : lam = star lam := sub_eq_zero.mp h4
  have him := congrArg Complex.im h5
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- Computes the trace of the coherence matrix across a horizontal slice. -/
def traceHamiltonian (slice : List ℕ) : ℂ :=
  slice.foldl (fun acc a => acc + crossBranchAmplitude a a) 0

/--
Computes the next horizontal topological slice moving downward by single prime steps,
sorted descending to match `krein`.
-/
def nextSlice (slice : List ℕ) : List ℕ :=
  let next_nodes := slice.flatMap (fun x =>
    let factors := distinctPrimeFactors x
    factors.map (fun p => x / p)
  )
  next_nodes.dedup.mergeSort (fun a b => b ≤ a)

/-- `nextSlice slice` is sorted in descending order (`a ≥ b`). -/
theorem nextSlice_sorted_desc (slice : List ℕ) :
    (nextSlice slice).Pairwise (fun a b => b ≤ a) := by
  unfold nextSlice
  have h := List.pairwise_mergeSort (le := fun (a b : ℕ) => decide (b ≤ a))
    (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (slice.flatMap (fun x => (distinctPrimeFactors x).map (fun p => x / p))).dedup
  exact h.imp (fun hab => by simpa using hab)

/-- `nextSlice slice` contains no duplicate nodes. -/
theorem nextSlice_nodup (slice : List ℕ) :
    (nextSlice slice).Nodup := by
  unfold nextSlice
  have hperm := List.mergeSort_perm
    (slice.flatMap (fun x => (distinctPrimeFactors x).map (fun p => x / p))).dedup
    (fun (a b : ℕ) => decide (b ≤ a))
  exact hperm.nodup_iff.mpr (List.nodup_dedup _)

/-- `nextSlice slice` is strictly descending (`a > b`). -/
theorem nextSlice_sorted_gt (slice : List ℕ) :
    (nextSlice slice).Pairwise (· > ·) := by
  have hdesc := nextSlice_sorted_desc slice
  have hnd := nextSlice_nodup slice
  exact (hdesc.and hnd).imp (fun ⟨hle, hne⟩ => by omega)

/-- Exact membership specification for `nextSlice slice`. -/
theorem mem_nextSlice_iff (slice : List ℕ) (y : ℕ) :
    y ∈ nextSlice slice ↔
      ∃ x ∈ slice, ∃ p, x ≠ 0 ∧ p.Prime ∧ p ∣ x ∧ y = x / p := by
  unfold nextSlice
  rw [List.mem_mergeSort, List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, hy⟩
    rw [List.mem_map] at hy
    rcases hy with ⟨p, hp, rfl⟩
    obtain ⟨hx0, hprime, hdvd⟩ := (mem_distinctPrimeFactors_iff x p).mp hp
    exact ⟨x, hx, p, hx0, hprime, hdvd, rfl⟩
  · rintro ⟨x, hx, p, hx0, hprime, hdvd, rfl⟩
    refine ⟨x, hx, List.mem_map.mpr ⟨p, ?_, rfl⟩⟩
    exact (mem_distinctPrimeFactors_iff x p).mpr ⟨hx0, hprime, hdvd⟩

/-- Sequence of downward slice states `(level, x, localDegree)`. -/
def emissionSpectrumDown (start : ℕ) (steps : ℕ) : List (ℕ × ℕ × ℕ) :=
  let rec loop (slice : List ℕ) (n : ℕ) (acc : List (ℕ × ℕ × ℕ)) :=
    match n with
    | 0 => acc.reverse
    | n' + 1 =>
        if slice.isEmpty then acc.reverse
        else if slice.all (fun x => x <= 1) then acc.reverse
        else
          let w := if slice.isEmpty then 0 else countFactors (slice.head!)
          let new_acc := slice.foldl (fun (lst : List (ℕ × ℕ × ℕ)) (x : ℕ) =>
            let deg := countFactors x
            (w, x, deg) :: lst
          ) acc
          let next_s := nextSlice slice
          loop next_s n' new_acc
  loop [start] steps []

end KinematicRiemann
