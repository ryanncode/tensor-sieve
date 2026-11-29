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
#print axioms AlpogeToy.Certificates.witnessEcP29Hasse_valid
#print axioms AlpogeToy.Certificates.witnessEcP5Ext2Crossing_valid

def main : IO Unit := do
  IO.println "All Lean 4 verification suites (TensorSieve, PTSymmetry, AlpogeToy) compiled cleanly."
