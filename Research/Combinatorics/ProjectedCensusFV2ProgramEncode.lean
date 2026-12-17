module
public import Research.Combinatorics.ProjectedCensusFV2ExtentTime

@[expose] public section
namespace ProjectedCensusFV2ProgramEncode
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)
open ProjectedCensusFV2Envelope (serialize reply_count)
open ProjectedCensusFV2RangeLoop (Index params row generate)
open ProjectedCensusFV2UnaryMath (params_spec)
open ProjectedCensusFV2ListScan (pack strip data emit)
open ProjectedCensusFV2ListEmit (each loop mapWords mapBits)
open ProjectedCensusFV2UnaryEq (branch)
open ProjectedCensusFV2WordOps
open ProjectedCensusFV2TupleClock (entry_length)
open ProjectedCensusFV2BitTab
open ProjectedCensusFV8 (Gate)
open ProjectedCensusFV8D (encodeCNF encodeClauses encodeLits gateCNF gatesCNF circuitCNF)
open ProjectedCensusFV2Evaluator (gateCode)
open ProjectedCensusFV2SkipBits (tail drop)
open ProjectedCensusFV2GateFrame (take)
open ProjectedCensusFV2Dispatch (casesOnTag)
open ProjectedCensusFV8D (CNF Clause)
open ProjectedCensusFV2GatePop (Bin bin truth tape)

open ProjectedCensusFV8C (Row parityExpr rowExpr xorE compile_length)
open ProjectedCensusFV8C (size)
open ProjectedCensusFV2MaskTime (codes)
open ProjectedCensusFV2ConvolutionTime (diff)

open ProjectedCensusFV8C (Expr batch outputWires andE orE)
open ProjectedCensusFV2AffineWire (rows)
open ProjectedCensusFV2TupleQueries (listRange)
variable {e f : α → Expr} {n k : α → ℕ} {l : α → List Expr}
open ProjectedCensusFV2ExpressionTime (ET move literal variableTime combine affine)
open ProjectedCensusFV2ExpressionList (pick mass before Family shift before_next prefixTime massTime)
open ProjectedCensusFV2FoldCompiler (tree fold)
open ProjectedCensusFV2EntryTime (table item)
open ProjectedCensusFV8C (Entry guard validExpr outputExpr getRow zeroRow)
open ProjectedCensusFV2EncodedLoop (access)
variable {w : α → Word} {t : α → List Entry}
open ProjectedCensusFV8B (wireMap)
open ProjectedCensusFV8D (decoder decodedInputs validWire guardedCore guardedGates tableExprs)
variable {g : α → Gate} {gs : α → List Gate} {o : α → ℕ} {ins : α → List ℕ}
open ProjectedCensusFV8G (Verifier Pair shorten inverseTable)
open ProjectedCensusFV2Inverse (width inverses)
open ProjectedCensusFV2Uniform (tables)
open ProjectedCensusFV2InverseRowsTime (pairs)
open ProjectedCensusFV2DecoderCompiler (compileTime valid expressions)
variable {s : α → Verifier} {m : α → ℕ}

open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV8 (readWire)
open ProjectedCensusFV8G (acceptB)
open ProjectedCensusFV8C (bounded eval compile_eval compile_valid size_pos)
open ProjectedCensusFV2BinaryInteger (binary)
open ProjectedCensusFV2Rewire (isBin unpack)

theorem convert (hn : NatTime x n) (hg : Poly x (fun i => gateCode (g i))) :
    Poly x (fun i => gate (n i) (g i)) := by
  have tag : BitTime x (fun i => isBin (g i)) := by
    have e (i : α) : ((gateCode (g i))[1]?).getD false = isBin (g i) := by cases g i <;> rfl
    simpa only [e] using ProjectedCensusFV2BitTab.read hg (n := fun _ => 1) (constant _ _)
  apply branch _ tag
  · let P := {i // isBin (g i) = true}
    let u := fun a : P => unpack (g a.val)
    have eq (a : P) : g a.val = bin (u a) := by
      have h := a.property
      unfold u
      cases q : g a.val <;> first | rfl | simp [q,isBin] at h
    have raw := thenRun (reindex hg (fun a : P => a.val)) (tail _)
    have data := thenRun raw (tail _)
    simp only [eq,bin,gateCode,List.tail_cons,List.append_assoc] at data
    obtain ⟨j,t⟩ := pieces (fun a => (u a).j)
      (fun a => encodeNat (u a).k ++ truth (u a)) data
    obtain ⟨k,v⟩ := pieces (fun a => (u a).k) (fun a => truth (u a)) t
    simp only [eq,bin,gate]
    have b := reindex hn (fun p : P => p.val)
    exact concat (constant _ [true]) (concat (concat (binary j b) (binary k b)) v)
  · have e (a : {i // isBin (g i) = false}) :
        gate (n a.val) (g a.val) = (gateCode (g a.val)).tail := by
      have h := a.property
      cases q : g a.val <;> first | rfl | simp [q,isBin] at h
    simp only [e]
    exact thenRun (reindex hg Subtype.val) (tail _)

theorem flat (n : ℕ) (gs : List Gate) : payload n gs = gs.flatMap (gate n) := by
  induction gs <;> simp_all [payload]

theorem gates (hn : NatTime x n) (hg : Poly x (fun i => tape (gs i)))
    (hl : NatTime x (fun i => (gs i).length)) :
    Poly x (fun i => payload (n i) (gs i)) := by
  let k := fun i => (gs i).length
  let h := fun i (j : ℕ) => (gs i)[j]?.getD (Gate.constant false)
  have eq (i : α) : gs i = (List.range (k i)).map (h i) := by
    apply List.ext_getElem
    · simp [k]
    intro j u _
    have lt : j < (gs i).length := by simpa using u
    simp [h,List.getElem?_eq_getElem lt]
  simp only [flat,eq,List.flatMap_map]
  apply generate k (fun i j => gate (n i) (h i j)) hl
  unfold ProjectedCensusFV2RangeLoop.Pointwise
  simp only [h,fun a : Index k => List.getElem?_eq_getElem
    (show a.val.2 < (gs a.val.1).length from a.property),Option.getD_some]
  exact convert (lift hn) (ProjectedCensusFV2GatePop.access (fun a : Index k => gs a.val.1)
    (fun a => a.val.2) (fun a => a.property) (lift hg) (params_spec x k).1)

theorem time (hs : Poly x (fun i => program (s i))) (hk : NatTime x k) :
    Poly x (fun i => encode (s i) (k i)) := by
  obtain ⟨a,b,c,d⟩ := fields hs
  have u := thenRun (plus _ _ a c) (ProjectedCensusFV2WidthScan.width _)
  exact concat (concat (concat (concat a hk) c) (binary b u)) (gates u d c)

end ProjectedCensusFV2ProgramEncode

#print axioms ProjectedCensusFV2ProgramEncode.convert
#print axioms ProjectedCensusFV2ProgramEncode.flat
#print axioms ProjectedCensusFV2ProgramEncode.gates
#print axioms ProjectedCensusFV2ProgramEncode.time
