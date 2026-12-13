import AlpogeToy.Contracts.CurveDomain
import Mathlib.Tactic.Linarith

/-!
# Point-Count Bounds and Zero-Multiplicity Witnesses

Defines the integer-exact Hasse-Weil contract `|N_q - (q + 1)|^2 ≤ 4 g^2 q`, the abstract
Stepanov vanishing-multiplicity witness `ZeroMultiplicityWitness`, and arithmetic upper bounds
derived from auxiliary polynomials vanishing to order `m` on a target rational subset `S`.
-/

namespace AlpogeToy.Contracts

/-- Integer-exact Hasse-Weil discrepancy bound `|N_q - (q + 1)|^2 ≤ 4 g^2 q`. -/
def satisfiesHasseWeilSq (d : CurveDomain) (projectivePoints : Nat) : Prop :=
  ((projectivePoints : Int) - ((d.fieldSize : Int) + 1)) ^ 2 ≤
    4 * (d.genus : Int) ^ 2 * (d.fieldSize : Int)

/-- Witness encoding a nonzero polynomial of degree ≤ `polyDegree` vanishing to order ≥ `m`
at every point of a finite subset of size `subsetSize`. -/
structure ZeroMultiplicityWitness where
  prime : Nat
  fieldSize : Nat
  subsetSize : Nat
  multiplicity : Nat
  polyDegree : Nat
  multiplicity_pos : 0 < multiplicity
  vanishing_bound : multiplicity * subsetSize ≤ polyDegree
  tags : List CharacteristicTag

namespace ZeroMultiplicityWitness

/-- Integer division upper bound `subsetSize ≤ polyDegree / multiplicity`. -/
theorem subsetSize_le_div (w : ZeroMultiplicityWitness) :
    w.subsetSize ≤ w.polyDegree / w.multiplicity := by
  exact (Nat.le_div_iff_mul_le w.multiplicity_pos).mpr (by
    rw [mul_comm]
    exact w.vanishing_bound)

/-- Indicator that the multiplicity order meets or crosses characteristic `p`,
where classical `1 / k!` derivatives fail unless replaced by Hasse hyperderivatives. -/
def crossedCharacteristicP (w : ZeroMultiplicityWitness) : Bool :=
  w.prime ≤ w.multiplicity

/-- Hyperelliptic / elliptic curve total-point upper bound deduced from an `S_+` witness
together with branch points `S_0` (`|S_0| ≤ branchDegree`). -/
def curvePointsUpperBound (subsetBound branchDegree : Nat) : Nat :=
  1 + 2 * subsetBound + branchDegree

theorem projectivePoints_le_of_split
    {nProj sPlus sZero branchDegree polyDeg mult : Nat}
    (hSplit : nProj = 1 + 2 * sPlus + sZero)
    (hBranch : sZero ≤ branchDegree)
    (hMultPos : 0 < mult)
    (hVanish : mult * sPlus ≤ polyDeg) :
    nProj ≤ curvePointsUpperBound (polyDeg / mult) branchDegree := by
  have hs : sPlus ≤ polyDeg / mult :=
    (Nat.le_div_iff_mul_le hMultPos).mpr (by simpa [mul_comm] using hVanish)
  unfold curvePointsUpperBound
  omega

end ZeroMultiplicityWitness

/-- Decidable check for concrete `CurveFixture` point counts satisfying Hasse-Weil. -/
def checkHasseWeilSqBool (q genus nProj : Nat) : Bool :=
  (((nProj : Int) - ((q : Int) + 1)) ^ 2) ≤ (4 * (genus : Int) ^ 2 * (q : Int))

/-- Equivalence between `checkHasseWeilSqBool` and `satisfiesHasseWeilSq`. -/
theorem checkHasseWeilSqBool_eq_true_iff (d : CurveDomain) (nProj : Nat) :
    checkHasseWeilSqBool d.fieldSize d.genus nProj = true ↔
      satisfiesHasseWeilSq d nProj := by
  unfold checkHasseWeilSqBool satisfiesHasseWeilSq
  simp

end AlpogeToy.Contracts
