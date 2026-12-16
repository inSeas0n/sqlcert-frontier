/-
  SQLCert — Deterministic Golden Vector Oracle (EmitGoldenVectors.lean)
  Executes the proved Pure-Init Lean 4.37.0 finite-relation evaluator from
  InhabitationAndRefinement.lean and emits canonical LF artifacts:
    - artifacts/golden_vectors.json
    - artifacts/golden_vectors.sha256

  Run via:
    lake -d lean env lean -D warningAsError=true -D warn.sorry=true --run EmitGoldenVectors.lean
-/

import InhabitationAndRefinement

open SQLCert

namespace EmitGolden

/-! ### Minimal Pure-Init FIPS 180-4 SHA-256 (Zero External Dependencies) -/

private def sha256K : Array UInt32 := #[
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
]

private def rotr32 (x : UInt32) (n : UInt32) : UInt32 :=
  (x >>> n) ||| (x <<< (32 - n))

private def u32ToHex (x : UInt32) : String :=
  let digits := "0123456789abcdef".toList.toArray
  Id.run do
    let mut out := ""
    for i in [0:8] do
      let shift : UInt32 := UInt32.ofNat (28 - 4 * i)
      let nib := ((x >>> shift) &&& 0xF).toNat
      out := out.push (digits.getD nib '0')
    return out

private def sha256Hex (input : String) : String :=
  let bytes := input.toUTF8
  let msgLen : UInt64 := UInt64.ofNat bytes.size
  let bitLen : UInt64 := msgLen * 8
  Id.run do
    let mut padded : Array UInt8 := Array.mkEmpty (bytes.size + 72)
    for b in bytes.data do
      padded := padded.push b
    padded := padded.push 0x80
    while padded.size % 64 != 56 do
      padded := padded.push 0x00
    for i in [0:8] do
      let shift : UInt64 := UInt64.ofNat (56 - 8 * i)
      padded := padded.push (UInt8.ofNat ((bitLen >>> shift) &&& 0xFF).toNat)
    let mut h0 : UInt32 := 0x6a09e667
    let mut h1 : UInt32 := 0xbb67ae85
    let mut h2 : UInt32 := 0x3c6ef372
    let mut h3 : UInt32 := 0xa54ff53a
    let mut h4 : UInt32 := 0x510e527f
    let mut h5 : UInt32 := 0x9b05688c
    let mut h6 : UInt32 := 0x1f83d9ab
    let mut h7 : UInt32 := 0x5be0cd19
    let nBlocks := padded.size / 64
    for blk in [0:nBlocks] do
      let base := blk * 64
      let mut w : Array UInt32 := Array.replicate 64 0
      for i in [0:16] do
        let b0 := (padded.getD (base + 4 * i) 0).toUInt32
        let b1 := (padded.getD (base + 4 * i + 1) 0).toUInt32
        let b2 := (padded.getD (base + 4 * i + 2) 0).toUInt32
        let b3 := (padded.getD (base + 4 * i + 3) 0).toUInt32
        w := w.set! i ((b0 <<< 24) ||| (b1 <<< 16) ||| (b2 <<< 8) ||| b3)
      for i in [16:64] do
        let w15 := w.getD (i - 15) 0
        let w2 := w.getD (i - 2) 0
        let s0 := (rotr32 w15 7) ^^^ (rotr32 w15 18) ^^^ (w15 >>> 3)
        let s1 := (rotr32 w2 17) ^^^ (rotr32 w2 19) ^^^ (w2 >>> 10)
        w := w.set! i (w.getD (i - 16) 0 + s0 + w.getD (i - 7) 0 + s1)
      let mut a := h0
      let mut b := h1
      let mut c := h2
      let mut d := h3
      let mut e := h4
      let mut f := h5
      let mut g := h6
      let mut hh := h7
      for i in [0:64] do
        let s1 := (rotr32 e 6) ^^^ (rotr32 e 11) ^^^ (rotr32 e 25)
        let ch := (e &&& f) ^^^ ((~~~e) &&& g)
        let temp1 := hh + s1 + ch + sha256K.getD i 0 + w.getD i 0
        let s0 := (rotr32 a 2) ^^^ (rotr32 a 13) ^^^ (rotr32 a 22)
        let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
        let temp2 := s0 + maj
        hh := g
        g := f
        f := e
        e := d + temp1
        d := c
        c := b
        b := a
        a := temp1 + temp2
      h0 := h0 + a
      h1 := h1 + b
      h2 := h2 + c
      h3 := h3 + d
      h4 := h4 + e
      h5 := h5 + f
      h6 := h6 + g
      h7 := h7 + hh
    return u32ToHex h0 ++ u32ToHex h1 ++ u32ToHex h2 ++ u32ToHex h3 ++
           u32ToHex h4 ++ u32ToHex h5 ++ u32ToHex h6 ++ u32ToHex h7

/-! ### Minimal Deterministic JSON Helpers -/

private def jStr (s : String) : String := "\"" ++ s ++ "\""
private def jOptNat : Option Nat → String
  | none   => "null"
  | some n => toString n

private def jListNat (xs : List Nat) : String :=
  "[" ++ String.intercalate ", " (xs.map toString) ++ "]"

private def jListOptNat (xs : List (Option Nat)) : String :=
  "[" ++ String.intercalate ", " (xs.map jOptNat) ++ "]"

private def jFactRow (r : FactRow) : String :=
  "{\"row_id\": " ++ toString r.rowId ++
  ", \"join_key\": " ++ jOptNat r.joinKey ++
  ", \"mult\": " ++ toString r.mult ++
  ", \"measure\": " ++ toString r.measure ++ "}"

private def jDimRow (d : DimRow) : String :=
  "{\"join_key\": " ++ jOptNat d.joinKey ++
  ", \"next_key\": " ++ jOptNat d.nextKey ++
  ", \"mult\": " ++ toString d.mult ++
  ", \"val\": " ++ jOptNat d.val ++ "}"

private def jPairList (xs : List (Nat × Nat)) : String :=
  "[" ++ String.intercalate ", " (xs.map (fun p => "[" ++ toString p.1 ++ ", " ++ toString p.2 ++ "]")) ++ "]"

private def val3Name : Val3 → String
  | Val3.fls => "FALSE"
  | Val3.tru => "TRUE"
  | Val3.unk => "UNKNOWN"

/-! ### Golden Vector Builders (Evaluated Directly by Proved Lean Definitions) -/

private def buildVal3Vectors : List String :=
  let eqCases : List (String × Option Nat × Option Nat) := [
    ("GV-01", some 5, some 5),
    ("GV-02", some 5, some 6),
    ("GV-03", some 5, none),
    ("GV-04", none, none)
  ]
  let eqJson := eqCases.map (fun (vid, a, b) =>
    let res := Val3.eqOpt a b
    let neg := Val3.kNot res
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"val3_eq\"" ++
    ", \"a\": " ++ jOptNat a ++
    ", \"b\": " ++ jOptNat b ++
    ", \"eq_tag\": " ++ toString (Val3.toNat res) ++
    ", \"eq_name\": " ++ jStr (val3Name res) ++
    ", \"ind3\": " ++ toString (Val3.ind3 res) ++
    ", \"not_tag\": " ++ toString (Val3.toNat neg) ++
    ", \"not_ind3\": " ++ toString (Val3.ind3 neg) ++ "}")
  let logicCases : List (String × Val3 × Val3) := [
    ("GV-05", Val3.tru, Val3.tru),
    ("GV-06", Val3.tru, Val3.unk),
    ("GV-07", Val3.fls, Val3.unk),
    ("GV-08", Val3.unk, Val3.unk),
    ("GV-09", Val3.tru, Val3.fls)
  ]
  let logicJson := logicCases.map (fun (vid, a, b) =>
    let conj := Val3.kAnd a b
    let disj := Val3.kOr a b
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"val3_logic\"" ++
    ", \"a_tag\": " ++ toString (Val3.toNat a) ++
    ", \"b_tag\": " ++ toString (Val3.toNat b) ++
    ", \"and_tag\": " ++ toString (Val3.toNat conj) ++
    ", \"and_ind3\": " ++ toString (Val3.ind3 conj) ++
    ", \"or_tag\": " ++ toString (Val3.toNat disj) ++
    ", \"or_ind3\": " ++ toString (Val3.ind3 disj) ++ "}")
  eqJson ++ logicJson

private def buildBagDistinctVectors : List String :=
  let cases : List (String × List Nat × Bool) := [
    ("GV-10", [1, 1, 1, 1], true),
    ("GV-11", [2, 1, 3], false),
    ("GV-12", [0, 1, 0, 1], true),
    ("GV-13", [5, 0, 2], false)
  ]
  cases.map (fun (vid, mults, keyUnique) =>
    let rawTotal := listSum mults (fun m => m)
    let distinctTotal := listSum mults (fun m => squash m)
    let idempTotal := listSum mults (fun m => squash (squash m))
    let elimSafe := rawTotal == distinctTotal
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"bag_distinct\"" ++
    ", \"multiplicities\": " ++ jListNat mults ++
    ", \"key_unique\": " ++ toString keyUnique ++
    ", \"raw_card\": " ++ toString rawTotal ++
    ", \"distinct_card\": " ++ toString distinctTotal ++
    ", \"double_distinct_card\": " ++ toString idempTotal ++
    ", \"distinct_elim_exact\": " ++ toString elimSafe ++ "}")

private def buildFanoutVectors : List String :=
  let cases : List (String × String × List FactRow × List DimRow) := [
    ("GV-14", "SC1_exact_1to1",
      [⟨1, some 10, 1, 100⟩, ⟨2, some 20, 1, 250⟩],
      [⟨some 10, none, 1, some 1⟩, ⟨some 20, none, 1, some 2⟩]),
    ("GV-15", "BUG1_SC2_order_lineitem_fanout",
      [⟨1, some 1, 1, 13⟩, ⟨2, some 2, 1, 5⟩],
      [⟨some 1, none, 15, some 1⟩, ⟨some 2, none, 16, some 2⟩]),
    ("GV-16", "BUG1_SC2_unmatched_and_fanout",
      [⟨1, some 1, 1, 100⟩, ⟨2, some 2, 1, 200⟩, ⟨3, some 3, 1, 50⟩],
      [⟨some 1, none, 3, some 10⟩, ⟨some 2, none, 1, some 20⟩]),
    ("GV-17", "NULL_eq_NULL_join_rejection",
      [⟨1, none, 1, 500⟩, ⟨2, some 10, 1, 75⟩],
      [⟨none, none, 3, none⟩, ⟨some 10, none, 1, some 1⟩]),
    ("GV-18", "SC1_left_join_missing_dim",
      [⟨1, some 10, 1, 40⟩, ⟨2, some 99, 1, 60⟩],
      [⟨some 10, none, 1, some 1⟩]),
    ("GV-19", "BUG1_many_to_many_bridge",
      [⟨1, some 7, 2, 30⟩, ⟨2, some 8, 1, 45⟩],
      [⟨some 7, none, 4, some 1⟩, ⟨some 8, none, 3, some 2⟩])
  ]
  cases.map (fun (vid, label, facts, dims) =>
    let baseS := evalBaseSum facts
    let innerS := evalInnerJoinSum facts dims
    let leftS := evalLeftJoinSum facts dims
    let semiS := evalSemijoinSum facts dims
    let leftPreS := evalLeftPreaggSum facts dims
    let maxMu := evalMaxJoinMult facts dims
    let fanoutFlag : Bool := decide (maxMu >= 2)
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"grain_fanout\"" ++
    ", \"label\": " ++ jStr label ++
    ", \"facts\": [" ++ String.intercalate ", " (facts.map jFactRow) ++ "]" ++
    ", \"dims\": [" ++ String.intercalate ", " (dims.map jDimRow) ++ "]" ++
    ", \"base_sum\": " ++ toString baseS ++
    ", \"inner_join_sum\": " ++ toString innerS ++
    ", \"left_join_sum\": " ++ toString leftS ++
    ", \"semijoin_sum\": " ++ toString semiS ++
    ", \"left_preagg_sum\": " ++ toString leftPreS ++
    ", \"max_join_mult\": " ++ toString maxMu ++
    ", \"fanout_detected\": " ++ toString fanoutFlag ++ "}")

private def buildTwoHopVector : String :=
  let facts : List FactRow := [⟨1, some 10, 1, 100⟩, ⟨2, some 20, 1, 50⟩]
  let dims1 : List DimRow := [⟨some 10, some 100, 1, some 1⟩, ⟨some 20, some 200, 1, some 2⟩]
  let dims2 : List DimRow := [⟨some 100, none, 3, some 7⟩, ⟨some 200, none, 2, some 8⟩]
  let baseS := evalBaseSum facts
  let hop1S := evalInnerJoinSum facts dims1
  let hop2S := evalTwoHopJoinSum facts dims1 dims2
  "    {\"id\": \"GV-20\"" ++
  ", \"category\": \"two_hop_fanout\"" ++
  ", \"facts\": [" ++ String.intercalate ", " (facts.map jFactRow) ++ "]" ++
  ", \"dims1\": [" ++ String.intercalate ", " (dims1.map jDimRow) ++ "]" ++
  ", \"dims2\": [" ++ String.intercalate ", " (dims2.map jDimRow) ++ "]" ++
  ", \"base_sum\": " ++ toString baseS ++
  ", \"hop1_sum\": " ++ toString hop1S ++
  ", \"hop2_sum\": " ++ toString hop2S ++
  ", \"fanout_detected\": " ++ toString (decide (hop2S > baseS)) ++ "}"

private def buildLeftPushdownVectors : List String :=
  -- Mode 0: strict `S.val = target` (BUG2 when unmatched)
  -- Mode 1: NULL-preserving `S.val IS NULL OR S.val = target` (SC3 when matched passes)
  let evalMode (mode : Nat) (sVals : List Nat) (matchFlag : Bool) (target : Nat) : Nat × Nat :=
    let onPred : Nat → Val3 := fun _ => if matchFlag then Val3.tru else Val3.fls
    let wherePred : Option Nat → Val3 := fun o =>
      if mode == 0 then
        Val3.eqOpt o (some target)
      else
        match o with
        | none => Val3.tru
        | some v => if v == target then Val3.tru else Val3.fls
    (leftJoinWhereMult sVals (fun _ => 1) onPred wherePred,
     leftJoinOnPushMult sVals (fun _ => 1) onPred wherePred)
  let cases : List (String × String × Nat × List Nat × Bool × Nat) := [
    ("GV-21", "BUG2_strict_where_unmatched", 0, [], false, 5),
    ("GV-22", "SC3_null_preserving_unmatched", 1, [], false, 5),
    ("GV-23", "SC3_null_preserving_matched", 1, [5, 5], true, 5),
    ("GV-24", "BUG2_strict_where_matched_mismatch", 0, [7], true, 5)
  ]
  cases.map (fun (vid, label, mode, sVals, matchFlag, target) =>
    let (wCount, onCount) := evalMode mode sVals matchFlag target
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"left_join_pushdown\"" ++
    ", \"label\": " ++ jStr label ++
    ", \"mode\": " ++ toString mode ++
    ", \"s_vals\": " ++ jListNat sVals ++
    ", \"on_matched\": " ++ toString matchFlag ++
    ", \"target\": " ++ toString target ++
    ", \"where_count\": " ++ toString wCount ++
    ", \"on_push_count\": " ++ toString onCount ++
    ", \"pushdown_exact\": " ++ toString (wCount == onCount) ++ "}")

private def buildNotInVectors : List String :=
  let cases : List (String × String × Option Nat × List (Option Nat)) := [
    ("GV-25", "BUG3_null_poison", some 1, [some 0, none]),
    ("GV-26", "not_in_match_with_null", some 1, [some 1, none]),
    ("GV-27", "not_null_exact_equiv", some 1, [some 0, some 2]),
    ("GV-28", "null_probe_differs", none, [some 0, some 2])
  ]
  cases.map (fun (vid, label, x, ys) =>
    let ni := sqlNotIn x ys
    let ne := sqlNotExists x ys
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"not_in_vs_not_exists\"" ++
    ", \"label\": " ++ jStr label ++
    ", \"probe\": " ++ jOptNat x ++
    ", \"subquery_vals\": " ++ jListOptNat ys ++
    ", \"not_in_tag\": " ++ toString (Val3.toNat ni) ++
    ", \"not_in_ind3\": " ++ toString (Val3.ind3 ni) ++
    ", \"not_exists_tag\": " ++ toString (Val3.toNat ne) ++
    ", \"not_exists_ind3\": " ++ toString (Val3.ind3 ne) ++
    ", \"ind3_equal\": " ++ toString (Val3.ind3 ni == Val3.ind3 ne) ++ "}")

private def buildCountVectors : List String :=
  let cases : List (String × List (Option Nat)) := [
    ("GV-29", [some 10, some 20, some 30]),
    ("GV-30", [some 10, none, some 30]),
    ("GV-31", [none, none])
  ]
  cases.map (fun (vid, rows) =>
    let cs := countStar rows
    let cc := countCol rows
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"count_star_vs_col\"" ++
    ", \"col_vals\": " ++ jListOptNat rows ++
    ", \"count_star\": " ++ toString cs ++
    ", \"count_col\": " ++ toString cc ++
    ", \"counts_equal\": " ++ toString (cs == cc) ++ "}")

private def buildAvgDecompVectors : List String :=
  let cases : List (String × String × Int × Int × Int × Int) := [
    ("GV-32", "SC5_equal_counts_exact", 10, 2, 20, 2),
    ("GV-33", "BUG5_unequal_counts_drift", 0, 2, 7, 3)
  ]
  cases.map (fun (vid, label, s1, n1, s2, n2) =>
    let lhs := 2 * n1 * n2 * (s1 + s2)
    let rhs := (s1 * n2 + s2 * n1) * (n1 + n2)
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"avg_decomp\"" ++
    ", \"label\": " ++ jStr label ++
    ", \"s1\": " ++ toString s1 ++
    ", \"n1\": " ++ toString n1 ++
    ", \"s2\": " ++ toString s2 ++
    ", \"n2\": " ++ toString n2 ++
    ", \"true_cross\": " ++ toString lhs ++
    ", \"avg_of_avg_cross\": " ++ toString rhs ++
    ", \"avg_of_avg_exact\": " ++ toString (lhs == rhs) ++ "}")

private def buildOrderLimitVectors : List String :=
  let cases : List (String × String × List (Nat × Nat) × Nat) := [
    ("GV-34", "unique_tiebreaker_deterministic", [(30, 1), (10, 2), (20, 3)], 2),
    ("GV-35", "duplicate_key_ambiguous", [(1, 10), (1, 20), (2, 30)], 1)
  ]
  cases.map (fun (vid, label, rows, lim) =>
    let uniq := hasUniqueKeys rows
    let top := evalOrderLimit rows lim
    "    {\"id\": " ++ jStr vid ++
    ", \"category\": \"order_limit\"" ++
    ", \"label\": " ++ jStr label ++
    ", \"rows\": " ++ jPairList rows ++
    ", \"limit\": " ++ toString lim ++
    ", \"unique_keys\": " ++ toString uniq ++
    ", \"top_rows\": " ++ jPairList top ++ "}")

def buildJsonPayload : String :=
  let allVecs :=
    buildVal3Vectors ++
    buildBagDistinctVectors ++
    buildFanoutVectors ++
    [buildTwoHopVector] ++
    buildLeftPushdownVectors ++
    buildNotInVectors ++
    buildCountVectors ++
    buildAvgDecompVectors ++
    buildOrderLimitVectors
  "{\n" ++
  "  \"schema_version\": \"sqlcert.golden_vectors.v1\",\n" ++
  "  \"lean_toolchain\": \"leanprover/lean4:v4.37.0\",\n" ++
  "  \"vector_count\": " ++ toString allVecs.length ++ ",\n" ++
  "  \"vectors\": [\n" ++
  String.intercalate ",\n" allVecs ++ "\n" ++
  "  ]\n" ++
  "}\n"

end EmitGolden

def main : IO Unit := do
  let cwd ← IO.currentDir
  let outDir : System.FilePath :=
    if cwd.fileName == some "lean" then
      (cwd.parent.getD cwd) / "artifacts"
    else
      cwd / "artifacts"
  IO.FS.createDirAll outDir
  let jsonPath := outDir / "golden_vectors.json"
  let shaPath := outDir / "golden_vectors.sha256"
  let payload := EmitGolden.buildJsonPayload
  let digest := EmitGolden.sha256Hex payload
  IO.FS.writeFile jsonPath payload
  IO.FS.writeFile shaPath (digest ++ "  golden_vectors.json\n")
  IO.println ("emitted " ++ toString jsonPath ++ " sha256=" ++ digest)
