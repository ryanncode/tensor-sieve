import PTSymmetry.MathlibCore.KreinSpace
import PTSymmetry.Physics.MajorantTopology

/-!
# J-Adjoint Operators and Projectors

This module defines $J$-self-adjoint operators, which represent valid physical
observables (Hamiltonians) in PT-Symmetric Quantum Mechanics despite being
non-Hermitian in the standard sense. It also provides the positive and negative
cone projection operators.
-/

namespace PTSymmetry

open LinearMap
open Mathlib.Analysis.InnerProductSpace.Krein

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [KreinSpace ℝ E] [HasJOperator ℝ E]

/--
Defines a linear operator `A` as $J$-self-adjoint natively within the Krein Space.
This permits an operator to be formally symmetric with respect to the indefinite
metric ($[Ax, y] = [x, Ay]$) even while breaking standard Hilbert adjoint rules.
Every non-isotropic eigenvector ($[v, v]_J \neq 0$) of a $J$-self-adjoint operator
has a real eigenvalue; complex-conjugate eigenvalue pairs can occur only on
isotropic eigenvectors (see `TensorSieve/Operator.lean`).
-/
class IsJAdjoint (A : E →ₗ[ℝ] E) : Prop where
  j_adjoint : ∀ x y : E,
    (KreinSpace.metric (R := ℝ) (V := E)).bilin (A x) y =
      (KreinSpace.metric (R := ℝ) (V := E)).bilin x (A y)

variable [MajorantPositiveDefinite E]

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

end PTSymmetry
