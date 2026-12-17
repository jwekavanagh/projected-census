module
public import Research.Combinatorics.ProjectedCensusFV2Rewire

@[expose] public section
namespace ProjectedCensusFV2ShortenTime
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

def program (s : Verifier) :=
  encodeNat s.n ++ (encodeNat s.o ++ (encodeNat s.gs.length ++ tape s.gs))

theorem fields (h : Poly x (fun i => program (s i))) :
    NatTime x (fun i => (s i).n) ∧ NatTime x (fun i => (s i).o) ∧
    NatTime x (fun i => (s i).gs.length) ∧ Poly x (fun i => tape (s i).gs) := by
  obtain ⟨a,t⟩ := pieces (fun i => (s i).n)
    (fun i => encodeNat (s i).o ++ (encodeNat (s i).gs.length ++ tape (s i).gs)) h
  obtain ⟨b,v⟩ := pieces (fun i => (s i).o) (fun i => encodeNat (s i).gs.length ++ tape (s i).gs) t
  exact ⟨a,b,pieces _ _ v⟩

theorem attach (hn : NatTime x n) (he : ET x e) (hl : Family x l)
    (hg : Poly x (fun i => tape (gs i))) (hc : NatTime x (fun i => (gs i).length))
    (ho : NatTime x o) :
    NatTime x (fun i => (guardedGates (n i) (e i) (l i) (gs i) (o i)).length) ∧
    Poly x (fun i => tape (guardedGates (n i) (e i) (l i) (gs i) (o i))) := by
  obtain ⟨d,len,v,u⟩ := compileTime hn he hl
  let remap := (fun i =>
      wireMap (decodedInputs (n i) (e i) (l i)).length
        (n i + (decoder (n i) (e i) (l i)).length) (decodedInputs (n i) (e i) (l i)))
  have f : ProjectedCensusFV2Rewire.Address x remap := ProjectedCensusFV2Rewire.mapTime (plus _ _ hn len) u
  have g := ProjectedCensusFV2Rewire.gates (f := remap) f hg hc
  have z := f id (ident _) ho
  constructor
  · simp only [ProjectedCensusFV8D.guarded_length]
    exact plus _ (fun _ => 1) (plus _ _ len hc) (constant _ _)
  · simp only [guardedGates,guardedCore,tape,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil]
    exact concat (concat d g) (concat (constant _ [true,true])
      (concat (concat v z) (constant _ [false,false,false,true])))

theorem time (hm : NatTime x m) (hs : Poly x (fun i => program (s i)))
    (lt : ∀ i, width (m i) < (s i).n) {ps : α → List Pair}
    (hp : Poly x (fun i => pairs (width (m i)) (ps i))) :
    Poly x (fun i => program (shorten (width (m i))
      (inverses (tables (m i)) (width (m i))) (s i) (ps i) (lt i))) := by
  obtain ⟨a,b,c,d⟩ := fields hs
  have one : NatTime x (fun _ => 1) := constant _ _
  have v := diff a one
  have ht := ProjectedCensusFV2DecoderTable.time hm a (fun i => Nat.le_of_lt (lt i)) hp
  obtain ⟨len,g⟩ := attach v (valid ht) (expressions ht a) d c b
  exact concat v (concat (diff (plus _ _ v len) one) (concat len g))

end ProjectedCensusFV2ShortenTime

#print axioms ProjectedCensusFV2ShortenTime.program
#print axioms ProjectedCensusFV2ShortenTime.fields
#print axioms ProjectedCensusFV2ShortenTime.attach
#print axioms ProjectedCensusFV2ShortenTime.time
