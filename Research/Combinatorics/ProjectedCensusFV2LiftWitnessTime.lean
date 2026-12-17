module
public import Research.Combinatorics.ProjectedCensusFV2ExpressionEval

@[expose] public section
namespace ProjectedCensusFV2LiftWitnessTime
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
open ProjectedCensusFV2C (decodeWord)
open ProjectedCensusFV8G (inverse_expr_bound)

theorem values (h : Family x l) (hw : Poly x w)
    (b : ∀ i, ∀ e ∈ l i, bounded (w i).length e) :
    Poly x (fun i => (l i).map (eval (readWire (w i)))) := by
  let k := fun i => (l i).length
  let f := fun i (a : Fin (k i)) => eval (readWire (w i)) (pick (l i) a.val)
  have eq (i : α) : (l i).map (eval (readWire (w i))) = List.ofFn (f i) := by
    apply List.ext_getElem
    · simp [k]
    intro j hj _
    have lt : j < (l i).length := by simpa using hj
    simp [f,pick,List.getElem?_eq_getElem lt]
  simp only [eq]
  apply tab _ f h.1
  have a := params_spec x k
  have u := h.2 (fun q : Index k => q.val.1) a.2 a.1 (fun q => q.property)
  apply ProjectedCensusFV2ExpressionEval.time u (lift hw)
  intro q
  apply b
  rw [pick,List.getElem?_eq_getElem (show q.val.2 < (l q.val.1).length from q.property)]
  exact List.getElem_mem _

theorem time (hm : NatTime x m) (hn : NatTime x (fun i => (s i).n))
    (lt : ∀ i, width (m i) < (s i).n) {ps : α → List Pair}
    (hp : Poly x (fun i => pairs (width (m i)) (ps i))) (hw : Poly x w)
    (len : ∀ i, (w i).length = (s i).n - 1) :
    Poly x (fun i => decodeWord (width (m i))
      (inverses (tables (m i)) (width (m i))) (s i) (ps i) (w i)) := by
  have t := ProjectedCensusFV2DecoderTable.time hm hn (fun i => Nat.le_of_lt (lt i)) hp
  apply values (expressions t hn) hw
  intro i e he
  rw [len]
  exact inverse_expr_bound _ _ _ _ (lt i) e (List.mem_cons_of_mem _ he)

end ProjectedCensusFV2LiftWitnessTime

#print axioms ProjectedCensusFV2LiftWitnessTime.values
#print axioms ProjectedCensusFV2LiftWitnessTime.time
