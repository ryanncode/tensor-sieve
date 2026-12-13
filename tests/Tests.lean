import Lean
import TensorSieve.TestSuite
import PTSymmetry
import AlpogeToy

#print axioms PTSymmetry.P_plus_add_P_minus
#print axioms PTSymmetry.GuptaBleuler.quotient_metric_well_defined
#print axioms AlpogeToy.FieldsAndCurves.stdAddChar_orthogonality
#print axioms AlpogeToy.FieldsAndCurves.scaledFourier_norm_sq
#print axioms AlpogeToy.Engines.alpoge_path_quadric_identity
#print axioms AlpogeToy.Engines.harmonicTerm_norm_sq_le
#print axioms AlpogeToy.Engines.alpoge_path_quadric_error_bound
#print axioms AlpogeToy.Engines.hasseDeriv_zmod_leibniz
#print axioms AlpogeToy.Engines.classical_factorial_zero_of_prime_le
#print axioms AlpogeToy.Engines.stepanov_vanishing_card_bound
#print axioms AlpogeToy.Engines.stepanov_local_ring_count
#print axioms AlpogeToy.Engines.scaledFourierMatrix_gram_eq_scalar
#print axioms AlpogeToy.Engines.seesaw_chain_two_adjoint
#print axioms AlpogeToy.Engines.ranks_chain_step_compat
#print axioms AlpogeToy.Contracts.isEllipticNonsingular_iff
#print axioms AlpogeToy.Contracts.checkHasseWeilSqBool_eq_true_iff
#print axioms AlpogeToy.Certificates.MultiplicityWitness.isValid_sound
#print axioms AlpogeToy.Certificates.witnessEcP29Hasse_valid
#print axioms AlpogeToy.Certificates.witnessEcP5Ext2Crossing_valid
#print axioms AlpogeToy.Certificates.ecP29_stepanov_bound_from_phi

section AutomatedAxiomGuard

open Lean Elab Command

private def isProjectModule (modName : Name) : Bool :=
  modName == `TensorSieve || (`TensorSieve).isPrefixOf modName ||
  modName == `PTSymmetry || (`PTSymmetry).isPrefixOf modName ||
  modName == `AlpogeToy || (`AlpogeToy).isPrefixOf modName

private def allowedAxioms : Array Name :=
  #[``propext, ``Classical.choice, ``Quot.sound]

/- Fail elaboration if any compiled project declaration uses `sorryAx`, `native_decide`
(`Lean.ofReduceBool` / `Lean.trustCompiler`), `unsafe`, or any non-standard axiom. -/
#eval show CommandElabM Unit from do
  let env ← getEnv
  let mut checked : Nat := 0
  let mut failures : Array String := #[]
  for (declName, cinfo) in env.constants.toList do
    let inProject :=
      match env.getModuleIdxFor? declName with
      | some idx => isProjectModule (env.header.moduleNames[idx.toNat]!)
      | none => !declName.isInternal && !(`AutomatedAxiomGuard).isPrefixOf declName
    if inProject && !declName.isInternal then
      if cinfo.isUnsafe then
        failures := failures.push s!"unsafe declaration: {declName}"
      let axs ← liftCoreM (Lean.collectAxioms declName)
      let bad := axs.filter (fun ax => !allowedAxioms.contains ax)
      if !bad.isEmpty then
        failures := failures.push s!"{declName} uses non-standard axioms: {bad.toList}"
      checked := checked + 1
  if !failures.isEmpty then
    throwError "Axiom audit failed:\n{String.intercalate "\n" failures.toList}"
  logInfo m!"Axiom guard passed: {checked} project declarations verified standard-axiom-only."

end AutomatedAxiomGuard

def main : IO Unit := do
  IO.println "All Lean 4 verification suites (TensorSieve, PTSymmetry, AlpogeToy) compiled cleanly."
