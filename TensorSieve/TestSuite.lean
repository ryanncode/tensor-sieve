import TensorSieve.KreinSpace
import TensorSieve.Kinematics
import TensorSieve.Operator
import TensorSieve.KreinBridge
import TensorSieve.Distribution
import TensorSieve.AxCal
import TensorSieve.FTNILO
import TensorSieve.LambdaRing
import TensorSieve.Theorem
import TensorSieve.PunctureMask
import TensorSieve.DiscreteTrace
import TensorSieve.GaloisRepresentation
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import TensorSieve.F1Descent
import TensorSieve.LawlessGeneric

/-!
# Formal Verification Test Suite for Tensor Sieve

This module acts as the central testing grounds for the formal formalization of the
non-Archimedean Riemann architecture. It runs strict compilation, algebra synthesis, and
computational evaluations across the core modules (`KreinSpace`, `Kinematics`,
`Operator`, and `Distribution`).

All proofs here correspond strictly to localized topological and functional bounds,
reserving infinite scaling boundaries for subsequent work.
-/

namespace KinematicRiemann.TestSuite
open KinematicRiemann
open LinearMap
open Finset

/-!
## 1. KreinSpace.lean Tests

Validates the geometric properties of the indefinite Krein Space metric, specifically
verifying the fundamental $J$-operator involution, orthogonal projections, and $J$-self-adjointness.
-/

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    [KreinSpace ℝ E] [HasJOperator ℝ E] [MajorantPositiveDefinite E]

/-
Verifies that the Majorant Topology correctly synthesizes as a strictly positive-definite
real Inner Product Space without clashing with the underlying indefinite metric.
-/
#synth InnerProductSpace ℝ (MajorantTopology E)

omit [HasJOperator ℝ E] [MajorantPositiveDefinite E] in
/--
Proves that the geometric intersection of the positive definite $V^+$ subspace
and the negative definite $V^-$ subspace resolves strictly to the zero vector ($\bot$).
-/
lemma V_plus_inter_V_minus_eq_bot :
    (KreinSpace.V_plus (R := ℝ) (V := E)) ⊓ (KreinSpace.V_minus (R := ℝ) (V := E)) = ⊥ :=
  (KreinSpace.is_compl (R := ℝ) (V := E)).inf_eq_bot

/--
Provides an explicit continuous geometric space (the real plane $\mathbb{R}^2$) equipped with
a canonical indefinite bilinear form (Minkowski-like) strictly for test evaluations.
-/
def myBilin : LinearMap.BilinForm ℝ (ℝ × ℝ) where
  toFun := fun x => {
    toFun := fun y => x.1 * y.1 - x.2 * y.2
    map_add' := fun y1 y2 => by simp [mul_add, sub_add] ; ring
    map_smul' := fun c y => by simp ; ring
  }
  map_add' := fun x1 x2 => LinearMap.ext fun y => by simp [add_mul] ; ring
  map_smul' := fun c x => LinearMap.ext fun y => by simp ; ring

/--
Proves that within an indefinite metric, non-zero vectors natively possess negative squared norms,
breaking standard Hilbert space rules and formally establishing the existence of $V^-$.
-/
theorem exists_negative_norm : ∃ x : ℝ × ℝ, myBilin x x < 0 := by
  use (0, 1)
  change (0 : ℝ) * 0 - 1 * 1 < 0
  norm_num

/--
Verifies that the symmetric orthogonal projection operator onto the $V^+$ subspace ($P^+$)
is strictly idempotent ($P^+ \circ P^+ = P^+$), utilizing the $J^2 = I$ involutive property.
-/
theorem P_plus_idempotent (x : MajorantTopology E) :
    P_plus (E := E) (P_plus (E := E) x) = P_plus (E := E) x := by
  have h_J : (continuousJ (E := E)) ((continuousJ (E := E)) x) = x := by
    let y : E := x
    have h : HasJOperator.J (R := ℝ) (V := E) (HasJOperator.J (R := ℝ) (V := E) y) = y := J_J_eq_x y
    exact h
  simp only [P_plus, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
    map_smul, map_add]
  erw [h_J]
  rw [add_comm _ x, ← add_smul]
  have h_half : ((2 : ℝ)⁻¹ + (2 : ℝ)⁻¹) = 1 := by norm_num
  rw [h_half, one_smul]

/--
Validates that the fundamental symmetry $J$ fulfills the explicit architectural bounds
of $J$-self-adjointness over the indefinite metric: $[Jx, y] = [x, Jy]$.
-/
instance : IsJAdjoint (HasJOperator.J (R := ℝ) (V := E)).toLinearMap where
  j_adjoint x y := HasJOperator.J_self_adjoint (R := ℝ) (V := E) x y

/-!
## 2. Kinematics.lean Tests

Validates the discrete structure of the non-Archimedean sieve, computing local connections
and enforcing zero-sum properties over the localized combinatorial Laplacian.
-/

/--
Synthesizes a concrete `Decidable` instance for evaluating prime sieve kinematic jumps,
bridging formal proofs with direct computational `#eval` assertions.
-/
instance (a b : SemanticAddress) : Decidable (isPrimeStep a b) :=
  -- Check the structural divisibility condition and prime factor requirement
  if h : a.val ∣ b.val ∧ (b.val / a.val).Prime then
    isTrue <| by
      -- Extract the prime factor linking the two addresses
      rcases h with ⟨h1, h2⟩
      use (b.val / a.val)
      -- Confirm the forward algebraic multiplication equates back to the target node
      exact ⟨h2, by rw [Nat.mul_div_cancel' h1]⟩
  else
    isFalse <| by
      -- Assume a valid prime transition exists to derive a contradiction
      intro ⟨p, hp1, hp2⟩
      apply h
      -- Prove `a` fundamentally divides `b`
      have h1 : a.val ∣ b.val := Dvd.intro p (Eq.symm hp2)
      refine ⟨h1, ?_⟩
      -- Confirm the prime quotient is exactly `p`
      have h_div : (b : ℕ) / (a : ℕ) = p := by
        rw [hp2]
        exact Nat.mul_div_cancel_left p a.property
      rw [h_div]
      exact hp1

#eval ("isPrimeStep 4 8 (expected true):", decide (isPrimeStep ⟨4, by decide⟩ ⟨8, by decide⟩))
#eval ("isPrimeStep 4 12 (expected true):", decide (isPrimeStep ⟨4, by decide⟩ ⟨12, by decide⟩))

/--
A localized algebraic proof demonstrating that within any formally bounded geometric `Finset`
containing the evaluated target, the cumulative sum across the combinatorial Laplacian strictly
equals zero.
-/
lemma laplacian_row_sum_eq_zero (a : SemanticAddress) (S : Finset SemanticAddress)
    (h_self : a ∈ S)
    (h_deg : S.sum (fun b => if a.val == b.val then (0 : ℤ) else adjacency a b) =
      localDegree a) :
    S.sum (fun b => combinatorialLaplacian a b) = 0 := by
  -- Decompose the local Laplacian into its separate degree and adjacency components
  have h_split : ∀ b, combinatorialLaplacian a b =
      (if a.val == b.val then (localDegree a : ℤ) else 0) +
      (if a.val == b.val then (0 : ℤ) else - adjacency a b) := by
    intro b
    dsimp [combinatorialLaplacian]
    split_ifs <;> ring
  -- Aggregate the sum linearly across the structured finite set
  calc S.sum (fun b => combinatorialLaplacian a b)
    _ = S.sum (fun b => (if a.val == b.val then (localDegree a : ℤ) else 0) +
        (if a.val == b.val then (0 : ℤ) else - adjacency a b)) := by
      apply Finset.sum_congr rfl
      intro b _
      exact h_split b
    -- Distribute the finite summation linearly over the isolated components
    _ = S.sum (fun b => if a.val == b.val then (localDegree a : ℤ) else 0) +
        S.sum (fun b => if a.val == b.val then (0 : ℤ) else - adjacency a b) := by
      rw [Finset.sum_add_distrib]
    -- Extract the negative sign to expose the bare positive adjacency
    _ = (localDegree a : ℤ) - S.sum (fun b =>
        if a.val == b.val then (0 : ℤ) else adjacency a b) := by
      -- Isolate the diagonal degree evaluation using the presence of the base node
      have h1 : S.sum (fun b => if a.val == b.val then (localDegree a : ℤ) else 0) =
          (localDegree a : ℤ) := by
        have h_single : S.sum (fun b => if a.val == b.val then (localDegree a : ℤ) else 0) =
            if a.val == a.val then (localDegree a : ℤ) else 0 := by
          apply Finset.sum_eq_single a
          · intro b _ hb_neq
            split_ifs with h_eq
            · exact (hb_neq (Subtype.ext (beq_iff_eq.mp h_eq).symm)).elim
            · rfl
          · intro h_not_in
            contradiction
        rw [h_single]
        simp
      -- Factoring out the localized negatives to reflect the -K transition topology
      have h2 : S.sum (fun b => if a.val == b.val then (0 : ℤ) else - adjacency a b) =
          - S.sum (fun b => if a.val == b.val then (0 : ℤ) else adjacency a b) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro b _
        split_ifs <;> ring
      rw [h1, h2]
      ring
    -- Nullify the final difference, confirming D - K dynamically resolves to 0 across the boundary
    _ = 0 := by
      rw [h_deg, sub_self]

/-- Every semantic address descends cleanly to `1` along minimal prime factors. -/
theorem kinematicSieve_120 : kinematicSieve ⟨120, by decide⟩ = 1 :=
  kinematicSieve_eq_one ⟨120, by decide⟩

/-!
## 3. Operator.lean Tests

Verifies computational integration properties mapping non-Archimedean $p$-adic behavior
straight through the Krein space into bounded Hamiltonian traces.
-/

#eval ("pAdicValuation 360 2 (expected 3):", pAdicValuation 360 2)
#eval ("pAdicValuation 360 7 (expected 0):", pAdicValuation 360 7)
#eval ("addressToKreinUnit 4 (expected (1, 0)):", addressToKreinUnit 4)
#eval ("addressToKreinUnit 8 (expected (0, 1)):", addressToKreinUnit 8)
#eval ("traceHamiltonian [7] (expected -1):", traceHamiltonian [7])

/-!
## 4. Distribution.lean Tests

Validates discrete topology constraints required for locally constant functions, including
Bruhat-Schwartz slicing mechanics and Haar Measure initializations.
-/

/--
Ensures that out-of-bounds slice queries correctly decay to the zero amplitude state.
-/
theorem sliceToFunction_10_246_5 : sliceToFunction 10 [2, 4, 6] 5 = 0 := rfl

/--
Proves that under the natively discrete topology of the integers, any target
evaluates to its own fully disjoint topological singleton component.
-/
lemma connectedComponent_eq_singleton (x : ℤ) : connectedComponent x = {x} := by
  exact _root_.connectedComponent_eq_singleton x

/--
Instantiates the canonical counting measure across $\mathbb{Z}$ as a strictly valid
left-invariant Adelic additive Haar Measure.
-/
noncomputable instance : AdelicMeasureSpace ℤ where
  volume := MeasureTheory.Measure.count
  is_add_haar_measure := {
    toIsAddLeftInvariant := inferInstance
    lt_top_of_isCompact := by
      intro K hK
      -- In a discrete topology, a compact set is strictly equivalent to a finite set
      have h_fin : K.Finite := hK.finite_of_discrete
      -- Consequently, its counting measure must be strictly less than topological infinity
      exact (MeasureTheory.Measure.count_apply_lt_top.mpr h_fin)
    open_pos := by
      intro U _ hU_nonempty
      -- Extract any element from the non-empty open set
      have ⟨x, hx⟩ := hU_nonempty
      have h_subset : {x} ⊆ U := Set.singleton_subset_iff.mpr hx
      -- Establish lower bound: measure of the set must be at least 1 (the measure of its singleton)
      have h_le : (1 : ENNReal) ≤ MeasureTheory.Measure.count U := by
        calc (1 : ENNReal) = MeasureTheory.Measure.count {x} := by
               rw [MeasureTheory.Measure.count_singleton]
             _ ≤ MeasureTheory.Measure.count U :=
               MeasureTheory.measure_mono (μ := MeasureTheory.Measure.count) h_subset
      intro h_zero
      -- Demonstrate that a measure of 0 contradicts the established lower bound of 1
      rw [h_zero] at h_le
      revert h_le
      norm_num
  }

#synth AdelicMeasureSpace ℤ

/-!
## 5. AxCal.lean Tests

Validates the constructive execution of division-free metrics.
-/

#eval ("AxCal Metric (2, 3) to (5, -1) expected 25:", DivisionFreeMetric.dist_sq (2, 3) ((5, -1) : ℤ × ℤ))

/-!
## 6. FTNILO.lean Tests

Validates classical logical mappings for MeLoCoToN architectures.
-/

#eval ("diracDeltaGate 5 5 expected 1:", diracDeltaGate 5 5)
#eval ("diracDeltaGate 5 4 expected 0:", diracDeltaGate 5 4)
#eval ("plusVector 3 0 expected 1:", plusVector 3 0)

/-!
## 7. LambdaRing.lean Tests

Validates the F1 descent data constraints and the polynomial firewalls (Adams Operations).
-/

#eval! ("LambdaRing.psi 3 5 (expected 5):", LambdaRing.psi 3 (5 : ℤ))
#eval! ("adamsFilter 3 5 (expected 5):", adamsFilter 3 (5 : ℤ))

/-!
## 8. Theorem.lean / AxCal SemanticAddress Metric Tests

Validates that `SemanticAddressMetric` computes the symmetric, division-free
`p`-adic `L¹` valuation divergence over `ℤ`.
-/

#eval ("SemanticAddress p-adic L1 distance 5 to 2 (expected 2):",
  @DivisionFreeMetric.dist_sq SemanticAddress SemanticAddressMetric (⟨5, by decide⟩) (⟨2, by decide⟩))
#guard @DivisionFreeMetric.dist_sq SemanticAddress SemanticAddressMetric (⟨5, by decide⟩) (⟨2, by decide⟩) == 2
#guard @DivisionFreeMetric.dist_sq SemanticAddress SemanticAddressMetric (⟨12, by decide⟩) (⟨18, by decide⟩) == 2

/-!
## 9. Adelic Integration & Galois Representation Tests

Validates the Phase 6.3 refactoring: shadow evaluators, Tate's Thesis structures,
and the `crossBranchAmplitude` operator tying Galois logic into the Krein metric.
-/

-- Diagonal: shared root is the number itself. 
-- The Krein metric formally assigns alternating positive/negative amplitudes.
-- Node 4 has unit (1, 0), so amplitude is +2.
-- Diagonal: shared root is the number itself. 
-- The Krein metric formally assigns alternating positive/negative amplitudes.
-- Node 4 has unit (1, 0), so amplitude is +2.
#guard KreinBilin (KreinScalarMul (countFactors 4 : ℤ) (addressToKreinUnit 4)) (1, 1) == 2

-- Node 8 has unit (0, 1), so amplitude is -3. This fails if Krein space is bypassed.
#guard KreinBilin (KreinScalarMul (countFactors 8 : ℤ) (addressToKreinUnit 8)) (1, 1) == -3

-- Off-diagonal with high valuation divergence (dist > w): should jam to 0
#guard (valuationDivergence 2 3 > countFactors (sharedSemanticRoot 2 3)) == true

-- Shared root (gcd=6, w=2). dist(12, 18) = 2. 
-- The real part drops to 0. The imaginary part applies anti-symmetric parity.
#guard (countFactors (sharedSemanticRoot 12 18) - valuationDivergence 12 18) == 0
#guard valuationDivergence 12 18 == 2

/-!
## 10. Lawless Generic, F1 Descent, and Maass Form Symmetries Tests

Validates the existence and correct typing of the fundamental theorems that formalize
the theoretical constraints on the Krein metric and F1 geometry.
-/

#check indefinite_not_posSemidef_of_neg_vec
#check adams_multiplicative
#check adams_additive
#check isMaximallySaturated_of_bound_le_card
#check sliceMatrix_isHermitian
#check sliceKreinOperator_isJAdjoint
#check krein_eigenvalue_real_of_non_isotropic
#check sliceKreinSpace
#check sliceHasJOperator
#check sliceMajorantPositiveDefinite
#check sliceRealKreinLinearMap_isJAdjoint
#check sliceRealKreinOp_eq_re_sliceKreinOperator
#check kinematicSieve_eq_one
#check concrete_prime_step_selberg_trace
#check discreteTracePow_two_eq_sq

/-!
## 11. Multiplicative Punctures and Global Spectral Invariance Tests

Validates the discrete counterpart to OpenAI's character puncture masks (Quasi-RH Section 4.1 & 5.1)
and the formal verification of the global spectral invariance theorem with zero remaining sorry stubs.
-/

#guard coprimalityMask 12 25 == 1
#guard coprimalityMask 12 18 == 0
#guard valuationZeroMask 3 10 == 1
#guard valuationZeroMask 3 12 == 0
#guard distinctPrimeFactors 6 == [2, 3]
#guard distinctPrimeFactors 252 == [2, 3, 7]
#guard nextSlice [6] == [3, 2]
#guard nextSlice [126, 84, 36] == [63, 42, 28, 18, 12]

#check coprimalityMask_consistency
#check coprimalityMask_eq_diracDeltaGate
#check coprimality_mobius_expansion
#check coprime_crossBranch_jam
#check leftToRightContraction_eq_mul
#check halfPartialTrace_eq_sum
#check trivialGaloisRepresentation
#check SemanticAddressMetric_symm
#check diagonalAmplitudeInt_eq
#check countFactors_div_prime
#check traceHamiltonian_is_int
#check traceHamiltonian_of_uniform_weight
#check sliceJ_of_uniform_weight
#check sliceKreinOperator_isHermitian_of_uniform_weight
#check distinctPrimeFactors_sorted_lt
#check distinctPrimeFactors_nodup
#check mem_distinctPrimeFactors_iff
#check nextSlice_sorted_desc
#check nextSlice_nodup
#check nextSlice_sorted_gt
#check mem_nextSlice_iff
#check crossBranchAmplitude_eq_intCast
#check sliceKreinOperator_entry_eq_intCast
#check traceHamiltonian_eq_intCast
#check global_spectral_invariance
#check global_spectral_invariance_canonical

/-!
## 12. Discrete Trace Identity and Prime Density Tests (Path 3)

Validates the constructive discrete Selberg-Weil trace identity connecting
combinatorial Laplacian traces to Bruhat-Tits prime valuation densities.
-/

#check laplacian_sq_entry_pointwise
#check laplacian_sq_diag_eq
#check discrete_trace_sq_laplacian_eq
#check trace_k_sq_eq_sum_omega
#check discrete_selberg_trace_identity
#check sum_omega_eq_sum_prime_densities
#check discrete_selberg_weil_explicit_formula

#print axioms discrete_selberg_weil_explicit_formula
#print axioms concrete_prime_step_selberg_trace
#print axioms sliceMatrix_isHermitian
#print axioms sliceKreinOperator_isJAdjoint
#print axioms krein_eigenvalue_real_of_non_isotropic
#print axioms sliceRealKreinLinearMap_isJAdjoint
#print axioms sliceRealKreinOp_eq_re_sliceKreinOperator
#print axioms kinematicSieve_eq_one
#print axioms leftToRightContraction_eq_mul
#print axioms traceHamiltonian_of_uniform_weight
#print axioms sliceJ_of_uniform_weight
#print axioms sliceKreinOperator_isHermitian_of_uniform_weight
#print axioms countFactors_div_prime
#print axioms distinctPrimeFactors_sorted_lt
#print axioms mem_distinctPrimeFactors_iff
#print axioms nextSlice_sorted_gt
#print axioms mem_nextSlice_iff
#print axioms crossBranchAmplitude_eq_intCast
#print axioms sliceKreinOperator_entry_eq_intCast
#print axioms traceHamiltonian_eq_intCast
#print axioms global_spectral_invariance
#print axioms global_spectral_invariance_canonical

end KinematicRiemann.TestSuite
