module
public import Research.Combinatorics.ProjectedCensusFV2GuardTime

@[expose] public section
namespace ProjectedCensusFV2EntryAccess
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

theorem defaultTime {β : Type} (l : α → List β) (enc : β → Word) (d : β)
    (h : Poly x (fun i => serialize ((l i).map enc))) (hk : NatTime x k) :
    Poly x (fun i => enc ((l i)[k i]?.getD d)) := by
  have len : NatTime x (fun i => (l i).length) := by
    simpa only [List.length_map] using ProjectedCensusFV2ListScan.length _ h
  let b := fun i => decide ((l i).length ≤ k i)
  apply branch b (ProjectedCensusFV2CoeffTime.leTime len hk)
  · have e (a : {i // b i = true}) : (l a.val)[k a.val]? = none :=
      List.getElem?_eq_none (of_decide_eq_true a.property)
    simp only [e,Option.getD_none]
    exact constant _ _
  · have lt (a : {i // b i = false}) : k a.val < (l a.val).length :=
      Nat.lt_of_not_ge (of_decide_eq_false a.property)
    simp only [fun a => List.getElem?_eq_getElem (lt a),Option.getD_some]
    exact access (β := fun _ => β) (fun a => l a.val) (fun _ => enc) _ lt
      (reindex h Subtype.val) (reindex hk Subtype.val)

theorem test {a : α → Entry} (h : Poly x (fun i => item (a i))) :
    ET x (fun i => ProjectedCensusFV8C.guard 0 (a i).code) :=
  ProjectedCensusFV2GuardTime.time (constant _ _)
    (thenRun h (first (fun i => (a i).code) (fun i => rows (a i).rows)))

theorem read {a : α → Entry} (h : Poly x (fun i => item (a i))) (hk : NatTime x k) :
    ET x (fun i => rowExpr (getRow (a i) (k i))) := by
  have u := thenRun h (second (fun i => (a i).code) (fun i => rows (a i).rows))
  exact affine (defaultTime (fun i => (a i).rows) ProjectedCensusFV2AffineWire.code zeroRow u hk)

theorem collection (f : α → Entry → Expr) (h : Poly x (fun i => table (t i)))
    (hf : ∀ {β : Type} (r : β → α) {y : β → Word} {a : β → Entry}, Poly y (fun i => x (r i)) →
      Poly y (fun i => item (a i)) → ET y (fun i => f (r i) (a i))) :
    Family x (fun i => (t i).map (f i)) := by
  constructor
  · simpa only [List.length_map] using ProjectedCensusFV2ListScan.length _ h
  intro β r y j hy hj lt
  simp only [List.length_map] at lt
  have u := access (β := fun _ => Entry) (fun i => t (r i)) (fun _ => item) j lt
    (thenRun hy (reindex h r)) hj
  have e (i : β) : pick ((t (r i)).map (f (r i))) (j i) =
      f (r i) ((t (r i))[j i]'(lt i)) := by
    rw [pick,List.getElem?_eq_getElem (by simpa using lt i)]
    simp
  simp only [e]
  exact hf r hy u

end ProjectedCensusFV2EntryAccess

#print axioms ProjectedCensusFV2EntryAccess.defaultTime
#print axioms ProjectedCensusFV2EntryAccess.test
#print axioms ProjectedCensusFV2EntryAccess.read
#print axioms ProjectedCensusFV2EntryAccess.collection
