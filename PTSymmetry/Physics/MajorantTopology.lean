import PTSymmetry.MathlibCore.KreinSpace
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The Fundamental Symmetry Operator ($J$) and Majorant Topology

This module defines the fundamental symmetry operator $J$ (in PT-symmetric QM,
this is the $C$ or $P$ parity operator). It demonstrates how this involutive
automorphism induces a positive-definite Majorant topology (the $CPT$ inner product)
from the underlying indefinite metric.
-/

namespace PTSymmetry

open LinearMap
open Mathlib.Analysis.InnerProductSpace.Krein

/--
The Fundamental Symmetry Operator ($J$).
A linear equivalence acting on the Krein Space that fulfills the strict
involutive property $J^2 = I$. In Physics, this is the Charge Conjugation
or Parity operator.
-/
class HasJOperator (R : Type*) (V : Type*) [CommRing R] [AddCommGroup V] [Module R V]
    [UniformSpace V] [KreinSpace R V] where
  J : V ≃ₗ[R] V
  J_involutive : J.trans J = LinearEquiv.refl R V
  J_self_adjoint : ∀ x y : V,
    (KreinSpace.metric (R := R) (V := V)).bilin (J x) y =
      (KreinSpace.metric (R := R) (V := V)).bilin x (J y)

/--
A type synonym for $V$ strictly utilized to isolate the positive-definite
Majorant topology induced by the $J$ operator. This prevents topological
clashes with the underlying indefinite metric.
-/
def MajorantTopology (V : Type*) := V

instance {V} [AddCommGroup V] : AddCommGroup (MajorantTopology V) :=
  ‹AddCommGroup V›

instance {R V} [CommRing R] [AddCommGroup V] [Module R V] : Module R (MajorantTopology V) :=
  ‹Module R V›

variable {E : Type*} [AddCommGroup E] [Module ℝ E]
    [UniformSpace E] [KreinSpace ℝ E] [HasJOperator ℝ E]

/--
The induced real Majorant inner product derived from the indefinite real symmetric
bilinear metric via the $J$-operator involution (`[x, y]_J = [Jx, y]`).
Specialized to `ℝ` because `KreinSpace.metric.bilin` is strictly bilinear
(over `ℂ`, a sesquilinear form is required instead of `LinearMap.BilinForm`).
-/
def majorantInner (x y : E) : ℝ :=
  (KreinSpace.metric (R := ℝ) (V := E)).bilin (HasJOperator.J (R := ℝ) (V := E) x) y

/--
The structural verification that the induced real `majorantInner` is strictly
positive-definite, turning `MajorantTopology E` into a real `InnerProductSpace`.
-/
class MajorantPositiveDefinite (E : Type*) [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [KreinSpace ℝ E] [HasJOperator ℝ E] where
  symm : ∀ x y : E, majorantInner (E := E) x y = majorantInner (E := E) y x
  nonneg : ∀ x : E, 0 ≤ majorantInner (E := E) x x
  definite : ∀ x : E, majorantInner (E := E) x x = 0 → x = 0
  add_left : ∀ x y z : E, majorantInner (E := E) (x + y) z =
    majorantInner (E := E) x z + majorantInner (E := E) y z
  smul_left : ∀ x y : E, ∀ r : ℝ, majorantInner (E := E) (r • x) y =
    r * majorantInner (E := E) x y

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

class MajorantCompleteSpace (E : Type*) [AddCommGroup E]
    [Module ℝ E] [UniformSpace E] [KreinSpace ℝ E] [HasJOperator ℝ E]
    [MajorantPositiveDefinite E] where
  complete : CompleteSpace (MajorantTopology E)

instance [MajorantPositiveDefinite E] [MajorantCompleteSpace E] :
    CompleteSpace (MajorantTopology E) :=
  MajorantCompleteSpace.complete (E := E)

variable [MajorantPositiveDefinite E]

omit [MajorantPositiveDefinite E] in
lemma J_J_eq_x (x : E) :
    HasJOperator.J (R := ℝ) (V := E) (HasJOperator.J (R := ℝ) (V := E) x) = x := by
  have h := HasJOperator.J_involutive (R := ℝ) (V := E)
  exact LinearEquiv.congr_fun h x

noncomputable def continuousJ :
    (MajorantTopology E) ≃L[ℝ] (MajorantTopology E) :=
  let J_lin_E := HasJOperator.J (R := ℝ) (V := E)
  let J_lin : (MajorantTopology E) ≃ₗ[ℝ] (MajorantTopology E) :=
    { toFun := fun x => J_lin_E (x : E)
      invFun := fun x => J_lin_E.symm (x : E)
      left_inv := fun x => J_lin_E.left_inv (x : E)
      right_inv := fun x => J_lin_E.right_inv (x : E)
      map_add' := fun x y => J_lin_E.map_add' (x : E) (y : E)
      map_smul' := fun r x => J_lin_E.map_smul' r (x : E) }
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

end PTSymmetry
