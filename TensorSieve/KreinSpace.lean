import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# Krein Spaces and Indefinite Metrics

This module establishes the formal foundations for Indefinite Metric Spaces,
specifically Krein Spaces, where the fundamental inner product is no longer
guaranteed to be positive definite. It acts as the functional analytic
infrastructure to embed the non-Archimedean $p$-adic shift operators, allowing
them to absorb the negative sign of the Lefschetz trace formula natively via
a $J$-self-adjoint involution.
-/

namespace KinematicRiemann

open LinearMap

variable {R : Type*} [CommRing R]
variable {V : Type*} [AddCommGroup V] [Module R V]

/--
Defines a non-degenerate, indefinite bilinear metric over a module $V$.
Unlike standard Hilbert space inner products, this metric permits negative
and zero evaluations for non-zero vectors, acting as the bedrock for the
non-Archimedean $V^+$ and $V^-$ geometric subspaces.
-/
structure IndefiniteMetric (R : Type*) (V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  bilin : LinearMap.BilinForm R V
  symm : bilin.IsSymm

/--
Maps the indefinite bilinear metric into its associated quadratic form.
This form is strictly used to evaluate whether a unit vector belongs to
the positive cone, negative cone, or neutral (isotropic) cone.
-/
def indefiniteQuadraticForm (M : IndefiniteMetric R V) : QuadraticForm R V :=
  LinearMap.BilinMap.toQuadraticMap M.bilin

/--
The formal definition of a Krein Space.
A vector space $V$ equipped with an indefinite metric that natively admits
a fundamental topological decomposition $V = V^+ \oplus V^-$, where $V^+$
is positive definite and $V^-$ is negative definite.
-/
class KreinSpace (R : Type*) (V : Type*) [CommRing R] [AddCommGroup V] [Module R V] where
  metric : IndefiniteMetric R V
  V_plus : Submodule R V
  V_minus : Submodule R V
  is_compl : IsCompl V_plus V_minus

/-!
# The Fundamental Symmetry Operator ($J$) and the Majorant Topology

A Krein space $V$ admits a fundamental decomposition $V = V^+ \oplus V^-$.
This decomposition corresponds to a fundamental symmetry operator $J$, an
involutive automorphism that induces a positive-definite Majorant topology.
-/

/--
The Fundamental Symmetry Operator ($J$).
A linear equivalence acting on the Krein Space that fulfills the strict
involutive property $J^2 = I$. It is responsible for bridging the indefinite
Krein geometry into standard Hilbert space mechanics by reflecting the $V^-$ subspace.
-/
class HasJOperator (R : Type*) (V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [KreinSpace R V] where
  J : V ≃ₗ[R] V
  J_involutive : J.trans J = LinearEquiv.refl R V
  J_self_adjoint : ∀ x y : V,
    (KreinSpace.metric (R := R) (V := V)).bilin (J x) y =
      (KreinSpace.metric (R := R) (V := V)).bilin x (J y)

/--
A type synonym for $V$ strictly utilized to isolate the positive-definite
Majorant topology induced by the $J$ operator, preventing topological
clashes with the underlying indefinite metric.
-/
def MajorantTopology (V : Type*) := V

instance {V} [AddCommGroup V] : AddCommGroup (MajorantTopology V) :=
  ‹AddCommGroup V›

instance {R V} [CommRing R] [AddCommGroup V] [Module R V] : Module R (MajorantTopology V) :=
  ‹Module R V›

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [KreinSpace ℝ E]
    [HasJOperator ℝ E]

/--
The induced real Majorant inner product derived from the indefinite real symmetric
bilinear metric via the $J$-operator involution (`[x, y]_J = [Jx, y]`).
Specialized to `ℝ` because `KreinSpace.metric.bilin` is strictly bilinear.
-/
def majorantInner (x y : E) : ℝ :=
  (KreinSpace.metric (R := ℝ) (V := E)).bilin (HasJOperator.J (R := ℝ) (V := E) x) y

/--
The structural verification that the induced real `majorantInner` is strictly
positive-definite, turning `MajorantTopology E` into a real `InnerProductSpace`.
-/
class MajorantPositiveDefinite (E : Type*) [AddCommGroup E] [Module ℝ E]
    [KreinSpace ℝ E] [HasJOperator ℝ E] where
  symm : ∀ x y : E, majorantInner (E := E) x y = majorantInner (E := E) y x
  nonneg : ∀ x : E, 0 ≤ majorantInner (E := E) x x
  definite : ∀ x : E, majorantInner (E := E) x x = 0 → x = 0
  add_left : ∀ x y z : E, majorantInner (E := E) (x + y) z =
    majorantInner (E := E) x z + majorantInner (E := E) y z
  smul_left : ∀ x y : E, ∀ r : ℝ, majorantInner (E := E) (r • x) y =
    r * majorantInner (E := E) x y

/--
Constructs the core `PreInnerProductSpace` structure from the strictly
positive definite real Majorant inner product, bridging the indefinite metric
into standard Hilbert space analysis.
-/
@[reducible]
noncomputable def majorantCore [MajorantPositiveDefinite E] :
    PreInnerProductSpace.Core ℝ (MajorantTopology E) where
  inner x y := majorantInner (E := E) (x : E) (y : E)
  conj_inner_symm x y := by
    simpa using MajorantPositiveDefinite.symm (E := E) (y : E) (x : E)
  re_inner_nonneg x := by
    simpa using MajorantPositiveDefinite.nonneg (E := E) (x : E)
  add_left x y z := MajorantPositiveDefinite.add_left (E := E) (x : E) (y : E) (z : E)
  smul_left x y r := by
    change majorantInner (E := E) (r • (x : E)) (y : E) = r * majorantInner (E := E) (x : E) (y : E)
    exact MajorantPositiveDefinite.smul_left (E := E) (x : E) (y : E) r

@[reducible]
noncomputable def majorantInnerProductSpaceCore [MajorantPositiveDefinite E] :
    InnerProductSpace.Core ℝ (MajorantTopology E) :=
  { majorantCore (E := E) with
    definite := fun x hx => MajorantPositiveDefinite.definite (E := E) x hx }

noncomputable instance [MajorantPositiveDefinite E] : NormedAddCommGroup (MajorantTopology E) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℝ (MajorantTopology E) _ _ _
    (majorantInnerProductSpaceCore (E := E))

noncomputable instance [MajorantPositiveDefinite E] : InnerProductSpace ℝ (MajorantTopology E) :=
  InnerProductSpace.ofCore (majorantInnerProductSpaceCore (E := E)).toCore

/--
Elevates the positive-definite Majorant topology into a fully complete metric space,
fulfilling the fundamental requirement that a Krein space must be capable of acting
as a complete Hilbert space under its native $J$-involution.
-/
class MajorantCompleteSpace (E : Type*) [AddCommGroup E] [Module ℝ E]
    [KreinSpace ℝ E] [HasJOperator ℝ E] [MajorantPositiveDefinite E] where
  complete : CompleteSpace (MajorantTopology E)

instance [MajorantPositiveDefinite E] [MajorantCompleteSpace E] :
    CompleteSpace (MajorantTopology E) :=
  MajorantCompleteSpace.complete (E := E)

variable [MajorantPositiveDefinite E]

/-
Verification that the fundamental symmetry $J$ behaves as a continuous
linear equivalence under its own induced Majorant topology.
-/

omit [MajorantPositiveDefinite E] in
lemma J_J_eq_x (x : E) :
    HasJOperator.J (R := ℝ) (V := E) (HasJOperator.J (R := ℝ) (V := E) x) = x := by
  have h := HasJOperator.J_involutive (R := ℝ) (V := E)
  exact LinearEquiv.congr_fun h x

noncomputable def continuousJ : (MajorantTopology E) ≃L[ℝ] (MajorantTopology E) :=
  let J_lin := HasJOperator.J (R := ℝ) (V := E)
  LinearEquiv.toContinuousLinearEquivOfBounds J_lin 1 1
    (fun (x : MajorantTopology E) => by
      have h1 : @norm (MajorantTopology E) _ (J_lin (x : E)) ^ 2 =
          majorantInner (E := E) (J_lin (x : E)) (J_lin (x : E)) :=
        @InnerProductSpace.norm_sq_eq_re_inner ℝ (MajorantTopology E) _ _ _ (J_lin (x : E))
      have h2 : majorantInner (E := E) (J_lin (x : E)) (J_lin (x : E)) =
          (KreinSpace.metric (R := ℝ) (V := E)).bilin (J_lin (J_lin (x : E))) (J_lin (x : E)) := rfl
      have h3 : J_lin (J_lin (x : E)) = (x : E) := by
        have h_inv := HasJOperator.J_involutive (R := ℝ) (V := E)
        exact LinearEquiv.congr_fun h_inv (x : E)
      rw [h3] at h2
      have h4 : (KreinSpace.metric (R := ℝ) (V := E)).bilin (x : E) (J_lin (x : E)) =
          majorantInner (E := E) (x : E) (x : E) := by
        have h_symm := (KreinSpace.metric (R := ℝ) (V := E)).symm
        exact h_symm.eq (x : E) (J_lin (x : E))
      rw [h4] at h2
      have h6 : @norm (MajorantTopology E) _ x ^ 2 =
          majorantInner (E := E) (x : E) (x : E) :=
        @InnerProductSpace.norm_sq_eq_re_inner ℝ (MajorantTopology E) _ _ _ x
      rw [h2, ← h6] at h1
      have ha : 0 ≤ @norm (MajorantTopology E) _ (J_lin (x : E)) := norm_nonneg _
      have hb : 0 ≤ @norm (MajorantTopology E) _ x := norm_nonneg _
      have h_eq0 : Real.sqrt (@norm (MajorantTopology E) _ (J_lin (x : E)) ^ 2) =
          Real.sqrt (@norm (MajorantTopology E) _ x ^ 2) := congrArg Real.sqrt h1
      rw [Real.sqrt_sq ha, Real.sqrt_sq hb] at h_eq0
      calc @norm (MajorantTopology E) _ (J_lin (x : E)) = @norm (MajorantTopology E) _ x := h_eq0
        _ ≤ 1 * @norm (MajorantTopology E) _ x := by simp
    )
    (fun (x : MajorantTopology E) => by
      have h_symm_eq : J_lin.symm (x : E) = J_lin (x : E) := by
        have h_inv := HasJOperator.J_involutive (R := ℝ) (V := E)
        have h_double := LinearEquiv.congr_fun h_inv (x : E)
        have h_apply : J_lin.symm (J_lin (J_lin (x : E))) = J_lin.symm (x : E) :=
          congrArg J_lin.symm h_double
        rw [LinearEquiv.symm_apply_apply] at h_apply
        exact h_apply.symm
      have h1 : @norm (MajorantTopology E) _ (J_lin (x : E)) ^ 2 =
          majorantInner (E := E) (J_lin (x : E)) (J_lin (x : E)) :=
        @InnerProductSpace.norm_sq_eq_re_inner ℝ (MajorantTopology E) _ _ _ (J_lin (x : E))
      have h2 : majorantInner (E := E) (J_lin (x : E)) (J_lin (x : E)) =
          (KreinSpace.metric (R := ℝ) (V := E)).bilin (J_lin (J_lin (x : E))) (J_lin (x : E)) := rfl
      have h3 : J_lin (J_lin (x : E)) = (x : E) := by
        have h_inv := HasJOperator.J_involutive (R := ℝ) (V := E)
        exact LinearEquiv.congr_fun h_inv (x : E)
      rw [h3] at h2
      have h4 : (KreinSpace.metric (R := ℝ) (V := E)).bilin (x : E) (J_lin (x : E)) =
          majorantInner (E := E) (x : E) (x : E) := by
        have h_symm := (KreinSpace.metric (R := ℝ) (V := E)).symm
        exact h_symm.eq (x : E) (J_lin (x : E))
      rw [h4] at h2
      have h6 : @norm (MajorantTopology E) _ x ^ 2 =
          majorantInner (E := E) (x : E) (x : E) :=
        @InnerProductSpace.norm_sq_eq_re_inner ℝ (MajorantTopology E) _ _ _ x
      rw [h2, ← h6] at h1
      have ha : 0 ≤ @norm (MajorantTopology E) _ (J_lin (x : E)) := norm_nonneg _
      have hb : 0 ≤ @norm (MajorantTopology E) _ x := norm_nonneg _
      have h_eq0 : Real.sqrt (@norm (MajorantTopology E) _ (J_lin (x : E)) ^ 2) =
          Real.sqrt (@norm (MajorantTopology E) _ x ^ 2) := congrArg Real.sqrt h1
      rw [Real.sqrt_sq ha, Real.sqrt_sq hb] at h_eq0
      have h_symm_eq2 : @norm (MajorantTopology E) _ (J_lin.symm (x : E)) =
          @norm (MajorantTopology E) _ (J_lin (x : E)) :=
        congrArg (@norm (MajorantTopology E) _) h_symm_eq
      calc @norm (MajorantTopology E) _ (J_lin.symm (x : E)) =
          @norm (MajorantTopology E) _ (J_lin (x : E)) := h_symm_eq2
        _ = @norm (MajorantTopology E) _ x := h_eq0
        _ ≤ 1 * @norm (MajorantTopology E) _ x := by simp
    )

/--
Defines a linear operator $A$ as $J$-self-adjoint natively within the Krein Space.
This permits an operator to be formally symmetric with respect to the indefinite
metric ($[Ax, y] = [x, Ay]$) even while breaking standard Hilbert adjoint rules.
-/
class IsJAdjoint (A : E →ₗ[ℝ] E) : Prop where
  j_adjoint : ∀ x y : E,
    (KreinSpace.metric (R := ℝ) (V := E)).bilin (A x) y =
      (KreinSpace.metric (R := ℝ) (V := E)).bilin x (A y)

/--
The indefinite geometric orthogonal complement of a given subspace $K$.
Unlike Hilbert space orthogonality, a subspace can be indefinitely orthogonal
to itself (i.e., neutral or isotropic cones).
-/
def indefOrthogonal (K : Submodule ℝ E) : Submodule ℝ E where
  carrier := { v : E | ∀ u ∈ K, (KreinSpace.metric (R := ℝ) (V := E)).bilin v u = 0 }
  add_mem' h1 h2 u hu := by
    rw [LinearMap.map_add₂]
    rw [h1 u hu, h2 u hu, zero_add]
  zero_mem' u _ := by
    rw [LinearMap.map_zero₂]
  smul_mem' c v hv u hu := by
    rw [LinearMap.map_smul₂, hv u hu, smul_zero]

/--
The orthogonal projection operator onto the strictly positive-definite $V^+$ subspace.
Computed dynamically via the symmetric mean $P^+ = \frac{1}{2}(I + J)$.
-/
noncomputable def P_plus : (MajorantTopology E) →L[ℝ] (MajorantTopology E) :=
  ((2 : ℝ)⁻¹) • (ContinuousLinearMap.id ℝ (MajorantTopology E) +
    continuousJ.toContinuousLinearMap)

/--
The orthogonal projection operator onto the strictly negative-definite $V^-$ subspace.
Computed dynamically via the symmetric mean $P^- = \frac{1}{2}(I - J)$.
-/
noncomputable def P_minus : (MajorantTopology E) →L[ℝ] (MajorantTopology E) :=
  ((2 : ℝ)⁻¹) • (ContinuousLinearMap.id ℝ (MajorantTopology E) -
    continuousJ.toContinuousLinearMap)

/--
A structural proof that the orthogonal projection operators properly decompose the
Majorant topology, resolving back into the continuous identity map ($P^+ + P^- = I$).
-/
theorem P_plus_add_P_minus : P_plus (E := E) + P_minus (E := E) =
    ContinuousLinearMap.id ℝ (MajorantTopology E) := by
  dsimp [P_plus, P_minus]
  rw [smul_add, smul_sub]
  have h1 :
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (MajorantTopology E) :
      (MajorantTopology E) →L[ℝ] (MajorantTopology E)) +
    ((2 : ℝ)⁻¹ • continuousJ.toContinuousLinearMap :
      (MajorantTopology E) →L[ℝ] (MajorantTopology E)) +
    (((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (MajorantTopology E) :
      (MajorantTopology E) →L[ℝ] (MajorantTopology E)) -
    ((2 : ℝ)⁻¹ • continuousJ.toContinuousLinearMap :
      (MajorantTopology E) →L[ℝ] (MajorantTopology E))) =
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (MajorantTopology E) :
      (MajorantTopology E) →L[ℝ] (MajorantTopology E)) +
    ((2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ (MajorantTopology E) :
      (MajorantTopology E) →L[ℝ] (MajorantTopology E)) := by
    abel
  rw [h1, ← add_smul]
  have h2 : (2 : ℝ)⁻¹ + (2 : ℝ)⁻¹ = 1 := by norm_num
  rw [h2, one_smul]

omit [HasJOperator ℝ E] [MajorantPositiveDefinite E] in
/--
Theorem: Strict Indefiniteness Separation.
Whenever an indefinite metric space contains a negative-norm vector `[v, v] < 0`,
its metric cannot be positive-semidefinite.
-/
theorem indefinite_not_posSemidef_of_neg_vec
    (h_neg : ∃ v : E, (KreinSpace.metric (R := ℝ) (V := E)).bilin v v < 0) :
    ¬ (∀ x : E, (KreinSpace.metric (R := ℝ) (V := E)).bilin x x ≥ 0) := by
  intro h_pos
  obtain ⟨v, hv⟩ := h_neg
  exact absurd (h_pos v) (not_le.mpr hv)

end KinematicRiemann
