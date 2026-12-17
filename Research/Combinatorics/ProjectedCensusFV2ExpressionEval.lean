module
public import Research.Combinatorics.ProjectedCensusFV2ShortenTime
public import Research.Combinatorics.ProjectedCensusFV2BinaryEval

@[expose] public section
namespace ProjectedCensusFV2ExpressionEval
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

theorem machine (s : α → Verifier) (w : α → Word) (hw : ∀ i, (w i).length = (s i).n) :
    Poly (fun i => entry (w i) ++ ProjectedCensusFV2Evaluator.tape (s i).gs (s i).o)
      (fun i => [acceptB (s i).n (s i).o (s i).gs (w i)]) := by
  simp only [ProjectedCensusFV2BinaryEval.entry_load]
  refine ⟨3*input+2+input*(6*input+12)+input+1,_,_,ProjectedCensusFV2Evaluator.machine,fun i => ?_⟩
  apply ProjectedCensusFV2VerifiedEval.machine_spec (s i) (w i) (hw i)
    (ProjectedCensusFV2Evaluator.input (s i) (w i)).length
  rw [ProjectedCensusFV2Evaluator.input,ProjectedCensusFV2VerifiedEval.load_length,
    ProjectedCensusFV2Evaluator.tape,List.length_append,hw]
  have := ProjectedCensusFV2BinaryEval.gates (s i).gs
  omega

theorem accept (hs : Poly x (fun i => program (s i))) (hw : Poly x w)
    (len : ∀ i, (w i).length = (s i).n) :
    BitTime x (fun i => acceptB (s i).n (s i).o (s i).gs (w i)) := by
  obtain ⟨_,o,_,g⟩ := fields hs
  exact thenRun (pair hw (concat g (concat (constant _ [false]) o))) (machine s w len)

theorem time (he : ET x e) (hw : Poly x w) (h : ∀ i, bounded (w i).length (e i)) :
    BitTime x (fun i => eval (readWire (w i)) (e i)) := by
  let k := fun i => (w i).length
  let g := fun i => ProjectedCensusFV8C.compile (k i) (e i)
  let v := fun i => (⟨k i,k i + (g i).length - 1,g i,compile_valid _ _ (h i),by
    unfold g; rw [compile_length]; have := size_pos (e i); omega⟩ : Verifier)
  have a := thenRun hw (ProjectedCensusFV2UnaryMath.length _)
  have b : NatTime x (fun i => (g i).length) := by simpa only [g,compile_length] using he.1
  have c := diff (plus _ _ a b) (show NatTime x (fun _ => 1) from constant _ _)
  have u : Poly x (fun i => program (v i)) :=
    concat a (concat c (concat b (he.2 id (ident _) a)))
  have z := accept u hw (fun _ => rfl)
  simpa only [v,k,g,acceptB,decide_true,Bool.true_and,fun i => compile_eval (w i) (e i) (h i)]
    using z

end ProjectedCensusFV2ExpressionEval

#print axioms ProjectedCensusFV2ExpressionEval.machine
#print axioms ProjectedCensusFV2ExpressionEval.accept
#print axioms ProjectedCensusFV2ExpressionEval.time
