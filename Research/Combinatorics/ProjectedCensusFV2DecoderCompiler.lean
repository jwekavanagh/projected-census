module
public import Research.Combinatorics.ProjectedCensusFV2EntryAccess

@[expose] public section
namespace ProjectedCensusFV2DecoderCompiler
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
open ProjectedCensusFV2EntryAccess (collection test)
open ProjectedCensusFV8D (tableExprs validWire decodedInputs decoder)

theorem valid (h : Poly x (fun i => table (t i))) : ET x (fun i => validExpr (t i)) := by
  let f := fun a : Entry => ProjectedCensusFV8C.guard 0 a.code
  have e (l : List Entry) : validExpr l = tree false true true true (l.map f) (.const false) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [validExpr,ih]; rfl
  simp only [e]
  apply fold _ _ _ _ _ (literal (b := fun _ => false) (constant _ _))
  apply collection (fun _ => f) h
  intro β r y a hy u
  exact test u

theorem output (h : Poly x (fun i => table (t i))) (hk : NatTime x k) :
    ET x (fun i => outputExpr (k i) (t i)) := by
  let f := fun j (a : Entry) => andE (ProjectedCensusFV8C.guard 0 a.code) (rowExpr (getRow a j))
  have e (j : ℕ) (l : List Entry) :
      outputExpr j l = tree false true true true (l.map (f j)) (.const false) := by
    induction l with
    | nil => rfl
    | cons a l ih => rw [outputExpr,ih]; rfl
  simp only [e]
  apply fold _ _ _ _ _ (literal (b := fun _ => false) (constant _ _))
  apply collection (fun i => f (k i)) h
  intro β r y a hy u
  exact combine false false false true (test u)
    (ProjectedCensusFV2EntryAccess.read u (thenRun hy (reindex hk r)))

theorem expressions (h : Poly x (fun i => table (t i))) (hk : NatTime x k) :
    Family x (fun i => tableExprs (k i) (t i)) :=
  ProjectedCensusFV2GuardTime.range k (fun i j => outputExpr j (t i)) hk
    (output (t := fun a : Index k => t a.val.1) (lift h) (params_spec x k).1)

theorem compileTime (hn : NatTime x n) (he : ET x e) (h : Family x l) :
    Poly x (fun i => tape (decoder (n i) (e i) (l i))) ∧
    NatTime x (fun i => (decoder (n i) (e i) (l i)).length) ∧
    NatTime x (fun i => validWire (n i) (e i)) ∧
    Poly x (fun i => codes (decodedInputs (n i) (e i) (l i))) := by
  have b := plus _ _ hn he.1
  simp only [decoder,batch,compile_length,List.length_append,ProjectedCensusFV2BatchCompiler.length,
    validWire,decodedInputs,tape,List.flatMap_append]
  exact ⟨concat (he.2 id (ident _) hn) (ProjectedCensusFV2BatchCompiler.time b h),
    plus _ _ he.1 (massTime h),diff b (n := fun _ => 1) (constant _ _),
    ProjectedCensusFV2BatchCompiler.outputs b h⟩

end ProjectedCensusFV2DecoderCompiler

#print axioms ProjectedCensusFV2DecoderCompiler.valid
#print axioms ProjectedCensusFV2DecoderCompiler.output
#print axioms ProjectedCensusFV2DecoderCompiler.expressions
#print axioms ProjectedCensusFV2DecoderCompiler.compileTime
