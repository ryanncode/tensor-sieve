import PTSymmetry.Physics.MajorantTopology
import PTSymmetry.MathlibCore.KreinBundle
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

namespace PTSymmetry.Physics

open Bundle Set ContinuousLinearMap
open scoped Manifold Bundle
open Mathlib.Analysis.InnerProductSpace.Krein
open Mathlib.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable (I : ModelWithCorners ℝ E H)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-
Defines a fiberwise field of J-operators acting on the real tangent bundle.
-/
class JOperatorField (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [KreinBundle I M] where
  fiber_J : ∀ x : M, HasJOperator ℝ (TangentSpace I x)

instance {x : M} [KreinBundle I M] [JOperatorField I M] : HasJOperator ℝ (TangentSpace I x) :=
  JOperatorField.fiber_J x

/-
Lifts the real Majorant topology to induce a positive-definite inner product
bundle across the tangent fibers.
-/
class MajorantBundle (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [KreinBundle I M] [JOperatorField I M] where
  fiber_majorant : ∀ x : M, MajorantPositiveDefinite (TangentSpace I x)

end PTSymmetry.Physics
