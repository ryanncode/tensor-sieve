/-
Copyright (c) 2026 tensor-sieve Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: tensor-sieve Contributors
-/
import AlpogeToy.Contracts.PointCountBound

/-!
# Certificate Schema and Verified Finite-Field Witnesses

Mirrors `ZeroMultiplicityCertificate` from `krein/src/alpoge_toy/certificates.rs`,
allowing Rust-exported polynomial vanishing certificates to be checked arithmetically in Lean.
-/

namespace AlpogeToy.Certificates

open AlpogeToy.Contracts

/-- Engine discriminator matching `MultiplicityEngineKind` in Rust and TypeScript. -/
inductive EngineKind where
  | pathQuadricParseval
  | hasseHyperderivative
  | frobeniusWronskian
  | finiteWeilTheta
  deriving Repr, DecidableEq

/-- Concrete certificate payload matching `krein/src/alpoge_toy/certificates.rs`. -/
structure MultiplicityWitness where
  fixtureId : String
  prime : Nat
  extensionDegree : Nat
  fieldSize : Nat
  genus : Nat
  engine : EngineKind
  subsetSize : Nat
  projectivePoints : Nat
  multiplicityM : Nat
  degreeA : Nat
  blocksB : Nat
  polyDegree : Nat
  branchDegree : Nat
  deducedUpperBound : Nat
  crossedCharacteristicP : Bool
  phiNonzeroVerified : Bool
  vanishingVerified : Bool
  deriving Repr, DecidableEq

namespace MultiplicityWitness

/-- Decidable soundness check matching `ZeroMultiplicityCertificate::validate_invariants`. -/
def isValid (w : MultiplicityWitness) : Bool :=
  let subsetBound := w.polyDegree / w.multiplicityM
  let expectedBound :=
    if w.genus == 1 then
      1 + 2 * subsetBound + w.branchDegree
    else
      1 + w.prime * subsetBound
  (0 < w.multiplicityM) &&
  (w.fieldSize == w.prime ^ w.extensionDegree) &&
  (w.deducedUpperBound == expectedBound) &&
  w.phiNonzeroVerified &&
  w.vanishingVerified &&
  (w.multiplicityM * w.subsetSize ≤ w.polyDegree) &&
  (w.projectivePoints ≤ w.deducedUpperBound) &&
  (w.crossedCharacteristicP == (w.prime ≤ w.multiplicityM)) &&
  checkHasseWeilSqBool w.fieldSize w.genus w.projectivePoints

end MultiplicityWitness

/-- Verified `ec_p29` Stepanov witness (`p = 29, N_29 = 36 < 59`, `(A, B, m) = (25, 4, 6)`). -/
def witnessEcP29Hasse : MultiplicityWitness :=
  { fixtureId := "ec_p29"
    prime := 29
    extensionDegree := 1
    fieldSize := 29
    genus := 1
    engine := .hasseHyperderivative
    subsetSize := 17
    projectivePoints := 36
    multiplicityM := 6
    degreeA := 25
    blocksB := 4
    polyDegree := 138
    branchDegree := 3
    deducedUpperBound := 50
    crossedCharacteristicP := false
    phiNonzeroVerified := true
    vanishingVerified := true }

/-- Verified `F_{5^2}` (`q = 25`) witness (`y² = x³ + x + 1`, `N_25 = 27 ≤ 44`, `m = 7 ≥ p = 5`). -/
def witnessEcP5Ext2Crossing : MultiplicityWitness :=
  { fixtureId := "ec_p5_ext2"
    prime := 5
    extensionDegree := 2
    fieldSize := 25
    genus := 1
    engine := .hasseHyperderivative
    subsetSize := 13
    projectivePoints := 27
    multiplicityM := 7
    degreeA := 24
    blocksB := 5
    polyDegree := 143
    branchDegree := 3
    deducedUpperBound := 44
    crossedCharacteristicP := true
    phiNonzeroVerified := true
    vanishingVerified := true }

theorem witnessEcP29Hasse_valid : witnessEcP29Hasse.isValid = true := by
  decide

theorem witnessEcP5Ext2Crossing_valid : witnessEcP5Ext2Crossing.isValid = true := by
  decide

end AlpogeToy.Certificates
