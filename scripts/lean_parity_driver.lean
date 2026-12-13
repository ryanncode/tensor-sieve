import Lean.Data.Json
import TensorSieve.Operator
import TensorSieve.Theorem
import AlpogeToy.Contracts.FixtureContract
import AlpogeToy.Certificates.CertificateSchema

open Lean
open KinematicRiemann
open AlpogeToy.Contracts
open AlpogeToy.Certificates

private def parseEngine (s : String) : EngineKind :=
  match s with
  | "path_quadric_parseval" => .pathQuadricParseval
  | "hasse_hyperderivative" => .hasseHyperderivative
  | "frobenius_wronskian" => .frobeniusWronskian
  | "finite_weil_theta" => .finiteWeilTheta
  | _ => .hasseHyperderivative

private def fixtureToJson (fx : CurveFixture) : Json :=
  let curveJson :=
    match fx.curve with
    | .ellipticWeierstrass a b =>
      Json.mkObj [
        ("kind", Json.str "elliptic_weierstrass"),
        ("a", toJson a),
        ("b", toJson b)
      ]
    | .artinSchreierQuadratic c =>
      Json.mkObj [
        ("kind", Json.str "artin_schreier_quadratic"),
        ("c", toJson c)
      ]
  Json.mkObj [
    ("id", Json.str fx.id),
    ("prime", toJson fx.prime),
    ("extension_degree", toJson fx.extensionDegree),
    ("genus", toJson fx.genus),
    ("curve", curveJson)
  ]

private def parseWitness (j : Json) : Except String MultiplicityWitness := do
  let fixtureId ← j.getObjValAs? String "fixture_id"
  let prime ← j.getObjValAs? Nat "prime"
  let extensionDegree ← j.getObjValAs? Nat "extension_degree"
  let fieldSize ← j.getObjValAs? Nat "field_size"
  let genus ← j.getObjValAs? Nat "genus"
  let engineStr ← j.getObjValAs? String "engine"
  let subsetSize ← j.getObjValAs? Nat "subset_size"
  let projectivePoints ← j.getObjValAs? Nat "projective_points"
  let multiplicityM ← j.getObjValAs? Nat "multiplicity_m"
  let degreeA ← j.getObjValAs? Nat "degree_a"
  let blocksB ← j.getObjValAs? Nat "blocks_b"
  let polyDegree ← j.getObjValAs? Nat "poly_degree"
  let branchDegree ← j.getObjValAs? Nat "branch_degree"
  let deducedUpperBound ← j.getObjValAs? Nat "deduced_upper_bound"
  let crossedCharacteristicP ← j.getObjValAs? Bool "crossed_characteristic_p"
  let phiNonzeroVerified ← j.getObjValAs? Bool "phi_nonzero_verified"
  let vanishingVerified ← j.getObjValAs? Bool "vanishing_verified"
  pure {
    fixtureId := fixtureId
    prime := prime
    extensionDegree := extensionDegree
    fieldSize := fieldSize
    genus := genus
    engine := parseEngine engineStr
    subsetSize := subsetSize
    projectivePoints := projectivePoints
    multiplicityM := multiplicityM
    degreeA := degreeA
    blocksB := blocksB
    polyDegree := polyDegree
    branchDegree := branchDegree
    deducedUpperBound := deducedUpperBound
    crossedCharacteristicP := crossedCharacteristicP
    phiNonzeroVerified := phiNonzeroVerified
    vanishingVerified := vanishingVerified
  }

private def okJson (val : Json) : Json :=
  Json.mkObj [("ok", Json.bool true), ("value", val)]

private def errJson (msg : String) : Json :=
  Json.mkObj [("ok", Json.bool false), ("error", Json.str msg)]

private def handleRequest (req : Json) : Json :=
  match req.getObjValAs? String "op" with
  | .error e => errJson s!"missing op: {e}"
  | .ok "echo" =>
    match req.getObjVal? "payload" with
    | .ok p => Json.mkObj [("ok", Json.bool true), ("payload", p)]
    | .error _ => Json.mkObj [("ok", Json.bool true), ("payload", Json.null)]
  | .ok "canonical_fixtures" =>
    okJson (Json.arr (canonicalFixtures.map fixtureToJson).toArray)
  | .ok "distinct_prime_factors" =>
    match req.getObjValAs? Nat "n" with
    | .ok n => okJson (toJson (distinctPrimeFactors n))
    | .error e => errJson e
  | .ok "count_factors" =>
    match req.getObjValAs? Nat "n" with
    | .ok n => okJson (toJson (countFactors n))
    | .error e => errJson e
  | .ok "valuation_divergence" =>
    match req.getObjValAs? Nat "a", req.getObjValAs? Nat "b" with
    | .ok a, .ok b => okJson (toJson (valuationDivergence a b))
    | _, _ => errJson "missing a or b"
  | .ok "next_slice" =>
    match req.getObjValAs? (List Nat) "slice" with
    | .ok slice => okJson (toJson (nextSlice slice))
    | .error e => errJson e
  | .ok "parity_sign" =>
    match req.getObjValAs? Nat "a" with
    | .ok a => okJson (toJson (paritySignInt a))
    | .error e => errJson e
  | .ok "cross_branch_amplitude" =>
    match req.getObjValAs? Nat "a", req.getObjValAs? Nat "b" with
    | .ok a, .ok b =>
      let p := crossBranchAmplitudeInt a b
      okJson (Json.arr #[toJson p.1, toJson p.2])
    | _, _ => errJson "missing a or b"
  | .ok "trace_hamiltonian" =>
    match req.getObjValAs? (List Nat) "slice" with
    | .ok slice =>
      okJson (Json.arr #[toJson (traceHamiltonianInt slice), toJson (0 : Int)])
    | .error e => errJson e
  | .ok "slice_krein_matrix" =>
    match req.getObjValAs? (List Nat) "slice" with
    | .ok slice =>
      let rows := slice.map fun a =>
        slice.map fun b =>
          let s := paritySignInt a
          let p := crossBranchAmplitudeInt a b
          Json.arr #[toJson (s * p.1), toJson (s * p.2)]
      okJson (Json.arr (rows.map (fun row => Json.arr row.toArray)).toArray)
    | .error e => errJson e
  | .ok "is_elliptic_nonsingular" =>
    match req.getObjValAs? Nat "p", req.getObjValAs? Int "a", req.getObjValAs? Int "b" with
    | .ok p, .ok a, .ok b => okJson (Json.bool (isEllipticNonsingular p a b))
    | _, _, _ => errJson "missing p, a, or b"
  | .ok "validate_witness" =>
    match req.getObjVal? "witness" with
    | .error e => errJson e
    | .ok wJson =>
      match parseWitness wJson with
      | .ok w => okJson (Json.bool w.isValid)
      | .error e => errJson e
  | .ok other => errJson s!"unknown op: {other}"

partial def loop (stdin : IO.FS.Stream) (stdout : IO.FS.Stream) : IO Unit := do
  let line ← stdin.getLine
  if line.isEmpty then
    return ()
  let trimmed := line.trimAscii.toString
  if !trimmed.isEmpty then
    let resp :=
      match Json.parse trimmed with
      | .ok req => handleRequest req
      | .error e => errJson s!"parse error: {e}"
    stdout.putStrLn resp.compress
    stdout.flush
  loop stdin stdout

def main : IO Unit := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  loop stdin stdout
