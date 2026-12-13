import AlpogeToy.Contracts.PointCountBound
import AlpogeToy.Engines.FrobeniusWronskian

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

def expectedBranchDegree (genus : Nat) : Nat :=
  if genus == 1 then 3 else genus

/-- Decidable soundness check matching `ZeroMultiplicityCertificate::validate_invariants`. -/
def isValid (w : MultiplicityWitness) : Bool :=
  let expectedBranch := expectedBranchDegree w.genus
  let subsetBound := w.polyDegree / w.multiplicityM
  let expectedBound :=
    if w.genus == 1 then
      1 + 2 * subsetBound + w.branchDegree
    else
      1 + w.prime * subsetBound
  (Nat.Prime w.prime) &&
  (1 ≤ w.extensionDegree) &&
  (0 < w.multiplicityM) &&
  (w.fieldSize == w.prime ^ w.extensionDegree) &&
  (w.branchDegree == expectedBranch) &&
  (w.deducedUpperBound == expectedBound) &&
  w.phiNonzeroVerified &&
  w.vanishingVerified &&
  (w.multiplicityM * w.subsetSize ≤ w.polyDegree) &&
  (w.projectivePoints ≤ w.deducedUpperBound) &&
  (w.crossedCharacteristicP == (w.prime ≤ w.multiplicityM)) &&
  checkHasseWeilSqBool w.fieldSize w.genus w.projectivePoints

/-- Soundness bridge from decidable `MultiplicityWitness.isValid` to domain and Hasse-Weil props. -/
theorem isValid_sound (w : MultiplicityWitness) (h : w.isValid = true) :
    let d : CurveDomain := ⟨w.prime, w.extensionDegree, w.genus⟩
    d.IsValid ∧
    0 < w.multiplicityM ∧
    w.fieldSize = d.fieldSize ∧
    w.branchDegree = expectedBranchDegree w.genus ∧
    w.multiplicityM * w.subsetSize ≤ w.polyDegree ∧
    w.projectivePoints ≤ w.deducedUpperBound ∧
    satisfiesHasseWeilSq d w.projectivePoints := by
  unfold isValid at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hprime, hext⟩, hpos⟩, hfs⟩, hbranch⟩, _⟩, _⟩, _⟩, hvan⟩, hpts⟩, _⟩, hhw⟩
  refine ⟨⟨hprime, hext⟩, hpos, hfs, hbranch, hvan, hpts, ?_⟩
  have hhw' : checkHasseWeilSqBool (⟨w.prime, w.extensionDegree, w.genus⟩ : CurveDomain).fieldSize
      (⟨w.prime, w.extensionDegree, w.genus⟩ : CurveDomain).genus w.projectivePoints = true := by
    simpa [CurveDomain.fieldSize, hfs] using hhw
  exact (checkHasseWeilSqBool_eq_true_iff ⟨w.prime, w.extensionDegree, w.genus⟩
    w.projectivePoints).mp hhw'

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

theorem witnessEcP29_forged_crossed_invalid :
    ({ witnessEcP29Hasse with crossedCharacteristicP := true }).isValid = false := by
  decide

theorem witnessEcP29_forged_bound_invalid :
    ({ witnessEcP29Hasse with deducedUpperBound := 51 }).isValid = false := by
  decide

theorem witnessEcP29_forged_composite_prime_invalid :
    ({ witnessEcP29Hasse with prime := 6, fieldSize := 6, crossedCharacteristicP := true }).isValid
      = false := by
  decide

theorem witnessEcP29_forged_zero_ext_invalid :
    ({ witnessEcP29Hasse with extensionDegree := 0, fieldSize := 1 }).isValid = false := by
  decide

theorem witnessEcP29_forged_branch_invalid :
    ({ witnessEcP29Hasse with branchDegree := 4, deducedUpperBound := 51 }).isValid = false := by
  decide

section PolynomialWitnessVerification

open Polynomial

/-- Horner polynomial reconstruction from ascending coefficient list `[c₀, c₁, …]`. -/
noncomputable def polyOfCoeffs {R : Type*} [Semiring R] : List R → R[X]
  | [] => 0
  | c :: cs => C c + X * polyOfCoeffs cs

lemma coeff_polyOfCoeffs {R : Type*} [Semiring R] :
    ∀ (cs : List R) (k : ℕ), (polyOfCoeffs cs).coeff k = cs.getD k 0
  | [], k => by simp [polyOfCoeffs]
  | c :: _, 0 => by simp [polyOfCoeffs]
  | _ :: cs, k + 1 => by
    simp [polyOfCoeffs, coeff_X_mul, coeff_polyOfCoeffs cs k]

lemma natDegree_polyOfCoeffs_le {R : Type*} [Semiring R] :
    ∀ cs : List R, (polyOfCoeffs cs).natDegree ≤ cs.length - 1
  | [] => by simp [polyOfCoeffs]
  | [_] => by simp [polyOfCoeffs]
  | c :: c' :: cs => by
    have h1 : (C c).natDegree ≤ (c :: c' :: cs).length - 1 := by simp
    have h2 : (X * polyOfCoeffs (c' :: cs)).natDegree ≤ (c :: c' :: cs).length - 1 := by
      have ih := natDegree_polyOfCoeffs_le (c' :: cs)
      have hx : (X * polyOfCoeffs (c' :: cs)).natDegree ≤
          (X : R[X]).natDegree + (polyOfCoeffs (c' :: cs)).natDegree := natDegree_mul_le
      have hx1 : (X : R[X]).natDegree ≤ 1 := natDegree_X_le
      simp only [List.length_cons] at ih ⊢
      omega
    exact le_trans (natDegree_add_le _ _) (max_le h1 h2)

lemma polyOfCoeffs_ne_zero_of_getD {R : Type*} [Semiring R]
    (cs : List R) (k : ℕ) (hk : cs.getD k 0 ≠ 0) :
    polyOfCoeffs cs ≠ 0 := by
  intro h0
  apply hk
  rw [← coeff_polyOfCoeffs cs k, h0, coeff_zero]

/-- One Horner shift step multiplying `ts` by `(X + r)` and adding `c`, truncated later to `m`. -/
def listTaylorShiftStep {R : Type*} [Semiring R] (c r : R) : List R → List R
  | [] => [c]
  | a :: as => (c + r * a) :: listTaylorShiftStep a r as

/-- Computes `[((hasseDeriv k) Φ).eval r | k < m]` in `O(m * deg Φ)` without `Nat.choose`. -/
def listTaylorTrunc {R : Type*} [Semiring R] (m : ℕ) (r : R) : List R → List R
  | [] => []
  | c :: cs => (listTaylorShiftStep c r (listTaylorTrunc m r cs)).take m

lemma getD_listTaylorShiftStep_zero {R : Type*} [Semiring R] (c r : R) (ts : List R) :
    (listTaylorShiftStep c r ts).getD 0 0 = c + r * ts.getD 0 0 := by
  cases ts <;> simp [listTaylorShiftStep]

lemma getD_listTaylorShiftStep_succ {R : Type*} [Semiring R] (c r : R) :
    ∀ (ts : List R) (k : ℕ),
      (listTaylorShiftStep c r ts).getD (k + 1) 0 = ts.getD k 0 + r * ts.getD (k + 1) 0
  | [], k => by cases k <;> simp [listTaylorShiftStep]
  | a :: as, 0 => by
    simp only [listTaylorShiftStep, List.getD_cons_succ, List.getD_cons_zero]
    exact getD_listTaylorShiftStep_zero a r as
  | a :: as, k + 1 => by
    simpa [listTaylorShiftStep] using getD_listTaylorShiftStep_succ a r as k

lemma getD_take_eq {R : Type*} [Zero R] :
    ∀ (m k : ℕ) (xs : List R), k < m → (xs.take m).getD k 0 = xs.getD k 0
  | _ + 1, _, [], _ => by simp
  | m + 1, 0, x :: xs, _ => by simp
  | m + 1, k + 1, x :: xs, hk => by
    have hk' : k < m := Nat.lt_of_succ_lt_succ hk
    simpa using getD_take_eq m k xs hk'

lemma getD_listTaylorTrunc_eq_taylor_coeff {R : Type*} [CommRing R]
    (m : ℕ) (r : R) :
    ∀ (cs : List R) {k : ℕ}, k < m →
      (listTaylorTrunc m r cs).getD k 0 = (taylor r (polyOfCoeffs cs)).coeff k
  | [], k, _ => by simp [listTaylorTrunc, polyOfCoeffs]
  | c :: cs, 0, hk => by
    simp only [listTaylorTrunc, getD_take_eq m 0 _ hk, getD_listTaylorShiftStep_zero,
      getD_listTaylorTrunc_eq_taylor_coeff m r cs hk]
    simp [polyOfCoeffs, taylor_C, taylor_X, add_mul, mul_comm r]
  | c :: cs, k + 1, hk => by
    have hk_le : k < m := Nat.lt_of_succ_lt hk
    simp only [listTaylorTrunc, getD_take_eq m (k + 1) _ hk, getD_listTaylorShiftStep_succ,
      getD_listTaylorTrunc_eq_taylor_coeff m r cs hk_le,
      getD_listTaylorTrunc_eq_taylor_coeff m r cs hk]
    simp [polyOfCoeffs, taylor_C, taylor_X, add_mul, mul_comm r]

theorem getD_listTaylorTrunc_eq_hasseDeriv_eval {R : Type*} [CommRing R]
    (m : ℕ) (r : R) (cs : List R) {k : ℕ} (hk : k < m) :
    (listTaylorTrunc m r cs).getD k 0 = (hasseDeriv k (polyOfCoeffs cs)).eval r := by
  rw [getD_listTaylorTrunc_eq_taylor_coeff m r cs hk, taylor_coeff]

/-- Native-`Nat` Taylor shift mod `p` for fast kernel reduction inside `decide`. -/
def natTaylorShiftStep (p c r : ℕ) : List ℕ → List ℕ
  | [] => [c % p]
  | a :: as => ((c + r * a) % p) :: natTaylorShiftStep p a r as

/-- Computes `listTaylorTrunc m (r : ZMod p) (cs.map Nat.cast)` in plain `Nat` mod `p`. -/
def natTaylorTrunc (p m r : ℕ) : List ℕ → List ℕ
  | [] => []
  | c :: cs => (natTaylorShiftStep p c r (natTaylorTrunc p m r cs)).take m

lemma map_natTaylorShiftStep (p c r : ℕ) :
    ∀ ts : List ℕ,
      (natTaylorShiftStep p c r ts).map (Nat.cast : ℕ → ZMod p) =
        listTaylorShiftStep (c : ZMod p) (r : ZMod p) (ts.map (Nat.cast : ℕ → ZMod p))
  | [] => by simp [natTaylorShiftStep, listTaylorShiftStep, ZMod.natCast_mod]
  | a :: as => by
    simp only [natTaylorShiftStep, listTaylorShiftStep, List.map_cons, ZMod.natCast_mod,
      Nat.cast_add, Nat.cast_mul, map_natTaylorShiftStep p a r as]

lemma map_natTaylorTrunc (p m r : ℕ) :
    ∀ cs : List ℕ,
      (natTaylorTrunc p m r cs).map (Nat.cast : ℕ → ZMod p) =
        listTaylorTrunc m (r : ZMod p) (cs.map (Nat.cast : ℕ → ZMod p))
  | [] => by simp [natTaylorTrunc, listTaylorTrunc]
  | c :: cs => by
    simp only [natTaylorTrunc, listTaylorTrunc, List.map_take, map_natTaylorShiftStep,
      map_natTaylorTrunc p m r cs, List.map_cons]

lemma getD_map_natCast (p k : ℕ) (xs : List ℕ) (hzero : xs.all (· % p == 0) = true) :
    (xs.map (Nat.cast : ℕ → ZMod p)).getD k 0 = 0 := by
  by_cases hk : k < xs.length
  · have hmem : xs[k] ∈ xs := List.getElem_mem hk
    have hmod : xs[k] % p = 0 := beq_iff_eq.mp ((List.all_eq_true.mp hzero) _ hmem)
    have hcast : ((xs[k] : ℕ) : ZMod p) = 0 := by
      rw [← ZMod.natCast_mod, hmod, Nat.cast_zero]
    simpa [List.getD_eq_getElem?_getD, hk] using hcast
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]

/-- Fast `Nat` check that all Taylor coefficients `< m` vanish mod `p` at every `r ∈ pts`. -/
def natVanishesToOrderOnList (p : ℕ) (cs pts : List ℕ) (m : ℕ) : Bool :=
  pts.all fun r => (natTaylorTrunc p m r cs).all (· % p == 0)

lemma natVanishesToOrderOnList_spec {p : ℕ} {cs pts : List ℕ} {m : ℕ}
    (h : natVanishesToOrderOnList p cs pts m = true) {r : ℕ} (hr : r ∈ pts) :
    (natTaylorTrunc p m r cs).all (· % p == 0) = true :=
  List.all_eq_true.mp h r hr

/-- Generic bridge: if the native-`Nat` Taylor check passes for `cs` over `pts`, then
`polyOfCoeffs (cs.map Nat.cast)` vanishes to order `≥ m` on every `x ∈ S` with `x.val ∈ pts`. -/
theorem vanishing_from_nat_check {p m : ℕ} [NeZero p] (cs pts : List ℕ) (S : Finset (ZMod p))
    (hS : ∀ x ∈ S, x.val ∈ pts)
    (hcheck : natVanishesToOrderOnList p cs pts m = true) :
    ∀ x ∈ S, ∀ k < m, (hasseDeriv k (polyOfCoeffs (cs.map Nat.cast))).eval x = 0 := by
  intro x hx k hk
  have hx_mem : x.val ∈ pts := hS x hx
  have hall : (natTaylorTrunc p m x.val cs).all (· % p == 0) = true :=
    natVanishesToOrderOnList_spec hcheck hx_mem
  have hcast_x : (x.val : ZMod p) = x := ZMod.natCast_zmod_val x
  rw [← hcast_x, ← getD_listTaylorTrunc_eq_hasseDeriv_eval m (x.val : ZMod p) (cs.map Nat.cast) hk]
  rw [← map_natTaylorTrunc p m x.val cs]
  exact getD_map_natCast p k _ hall

/-- End-to-end generic polynomial-certificate bridge: given a concrete `Nat` coefficient list `cs`
whose reduced leading coefficient is nonzero mod `p` and whose native-`Nat` Taylor check passes
on `pts` (covering `S`), deduces `m * S.card ≤ natDegree Φ ≤ cs.length - 1`. -/
theorem stepanov_bound_from_nat_check {p m : ℕ} [Fact (Nat.Prime p)]
    (cs pts : List ℕ) (S : Finset (ZMod p))
    (hne_lead : (cs.map (Nat.cast : ℕ → ZMod p)).getD (cs.length - 1) 0 ≠ 0)
    (hS : ∀ x ∈ S, x.val ∈ pts)
    (hcheck : natVanishesToOrderOnList p cs pts m = true) :
    m * S.card ≤ (polyOfCoeffs (cs.map (Nat.cast : ℕ → ZMod p))).natDegree ∧
      (polyOfCoeffs (cs.map (Nat.cast : ℕ → ZMod p))).natDegree ≤ cs.length - 1 := by
  have hne : polyOfCoeffs (cs.map (Nat.cast : ℕ → ZMod p)) ≠ 0 :=
    polyOfCoeffs_ne_zero_of_getD (cs.map Nat.cast) (cs.length - 1) hne_lead
  have hvan : ∀ x ∈ S, ∀ k < m,
      (hasseDeriv k (polyOfCoeffs (cs.map (Nat.cast : ℕ → ZMod p)))).eval x = 0 :=
    vanishing_from_nat_check cs pts S hS hcheck
  have hbound :=
    AlpogeToy.Engines.stepanov_vanishing_card_bound
      (polyOfCoeffs (cs.map (Nat.cast : ℕ → ZMod p))) hne S m hvan
  have hdeg : (polyOfCoeffs (cs.map (Nat.cast : ℕ → ZMod p))).natDegree ≤ cs.length - 1 := by
    simpa [List.length_map] using
      natDegree_polyOfCoeffs_le (cs.map (Nat.cast : ℕ → ZMod p))
  exact ⟨hbound, hdeg⟩

/-- Raw `Nat` coefficients of `Φ ∈ F_29[X]` (`y² = x³ + x + 1`, `ec_p29`, `m = 6`). -/
def ecP29PhiNat : List ℕ :=
  [ 0, 0, 0, 0, 0, 0, 6, 28, 5, 11, 23, 25, 3, 11, 18, 25, 25, 3, 1, 25
  , 11, 10, 5, 21, 16, 16, 11, 24, 7, 22, 19, 5, 28, 4, 6, 9, 24, 15, 23, 12
  , 8, 10, 8, 1, 8, 27, 1, 25, 17, 9, 12, 10, 11, 23, 8, 4, 14, 6, 26, 3
  , 9, 6, 10, 4, 21, 19, 20, 15, 12, 6, 2, 0, 14, 26, 11, 24, 16, 3, 15, 10
  , 12, 18, 16, 21, 12, 7, 8, 21, 20, 20, 4, 12, 2, 4, 7, 9, 0, 3, 22, 11
  , 20, 26, 10, 16, 15, 7, 3, 20, 9, 7, 7, 17, 22, 22, 8, 10, 27, 25, 15, 18
  , 24, 6, 22, 23, 26, 3, 11, 4, 12, 19, 16, 10, 26, 20, 14, 7, 22, 26, 23 ]

/-- Exact degree-138 auxiliary polynomial `Φ ∈ F_29[X]` (`ec_p29`, `m = 6`). -/
def ecP29PhiCoeffs : List (ZMod 29) :=
  ecP29PhiNat.map Nat.cast

/-- Target `S_+ = {x ∈ F_29 : (x³ + x + 1)^14 = 1}` for `ec_p29` (`|S_+| = 17`). -/
def ecP29TargetSubset : Finset (ZMod 29) :=
  Finset.univ.filter fun x : ZMod 29 => (x ^ 3 + x + 1) ^ 14 = 1

lemma ecP29TargetSubset_card : ecP29TargetSubset.card = 17 := by
  decide

lemma ecP29PhiNat_length : ecP29PhiNat.length = 139 := by
  decide +kernel

lemma ecP29PhiCoeffs_lead_nonzero :
    (ecP29PhiNat.map (Nat.cast : ℕ → ZMod 29)).getD (ecP29PhiNat.length - 1) 0 ≠ 0 := by
  rw [ecP29PhiNat_length]
  decide +kernel

/-- Concrete target `S_+` elements in `0..28` for `ec_p29`. -/
def ecP29TargetNat : List ℕ :=
  [0, 6, 8, 10, 11, 12, 13, 14, 16, 17, 18, 19, 22, 24, 25, 27, 28]

lemma ecP29Phi_vanishes_bool :
    natVanishesToOrderOnList 29 ecP29PhiNat ecP29TargetNat 6 = true := by
  decide +kernel

lemma ecP29TargetSubset_val_mem :
    ∀ x ∈ ecP29TargetSubset, x.val ∈ ecP29TargetNat := by
  decide +kernel

/-- End-to-end kernel-checked polynomial proof for `ec_p29`: `ecP29PhiNat` yields a nonzero
degree-`≤ 138` polynomial vanishing to Hasse order `≥ 6` on `ecP29TargetSubset`, proving
`6 * |S_+| ≤ deg Φ ≤ 138` without trusting boolean certificate flags. -/
theorem ecP29_stepanov_bound_from_phi :
    6 * ecP29TargetSubset.card ≤ (polyOfCoeffs ecP29PhiCoeffs).natDegree ∧
      (polyOfCoeffs ecP29PhiCoeffs).natDegree ≤ 138 := by
  haveI : Fact (Nat.Prime 29) := ⟨by decide⟩
  have hres := stepanov_bound_from_nat_check ecP29PhiNat ecP29TargetNat ecP29TargetSubset
    ecP29PhiCoeffs_lead_nonzero ecP29TargetSubset_val_mem ecP29Phi_vanishes_bool
  rw [ecP29PhiNat_length] at hres
  exact hres

end PolynomialWitnessVerification

end AlpogeToy.Certificates
