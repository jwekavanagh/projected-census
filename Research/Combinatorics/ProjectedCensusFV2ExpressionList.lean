module
public import Research.Combinatorics.ProjectedCensusFV2ExpressionTime

@[expose] public section
namespace ProjectedCensusFV2ExpressionList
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

def pick (l : List Expr) (j : ℕ) : Expr := l[j]?.getD (.const false)

def mass (l : List Expr) := (l.map size).sum

def before (l : List Expr) (j : ℕ) := mass (l.take j)

def Family (x : α → Word) (l : α → List Expr) : Prop :=
  NatTime x (fun i => (l i).length) ∧
  ∀ {β : Type} (r : β → α) {y : β → Word} {j : β → ℕ}, Poly y (fun i => x (r i)) →
    NatTime y j → (∀ i, j i < (l (r i)).length) →
    ET y (fun i => pick (l (r i)) (j i))

theorem shift (h : Family x l) {β : Type} (r : β → α) {y : β → Word}
    (hy : Poly y (fun i => x (r i))) : Family y (fun i => l (r i)) := by
  refine ⟨thenRun hy (reindex h.1 r),?_⟩
  intro γ s z j hz hj lt
  exact h.2 (fun i => r (s i)) (thenRun hz (reindex hy s)) hj lt

theorem before_next (l : List Expr) (j : ℕ) (hj : j < l.length) :
    before l (j+1) = before l j + size (pick l j) := by
  unfold before mass pick
  rw [List.take_add_one,List.getElem?_eq_getElem hj,List.map_append,List.sum_append]
  simp

theorem before_eq (l : List Expr) (j : ℕ) (hj : j ≤ l.length) :
    (List.range j).flatMap (fun t => List.replicate (size (pick l t)) true) =
      List.replicate (before l j) true := by
  induction j with
  | zero => simp [before,mass]
  | succ j ih =>
    rw [List.range_succ,List.flatMap_append,ih (by omega),before_next l j hj,
      List.replicate_add]
    simp

theorem prefixTime (h : Family x l) (hk : NatTime x k) (le : ∀ i, k i ≤ (l i).length) :
    NatTime x (fun i => before (l i) (k i)) := by
  have a := params_spec x k
  have b := (h.2 (fun q : Index k => q.val.1) a.2 a.1
    (fun q => lt_of_lt_of_le q.property (le q.val.1))).1
  have u := generate k (fun i j => List.replicate (size (pick (l i) j)) true) hk
    (by simpa only [Nat.sub_zero,ProjectedCensusFV2RangeLoop.Pointwise] using ProjectedCensusFV2UnaryEq.diff _ (fun _ => 0) b (constant _ _))
  have e (i : α) := before_eq (l i) (k i) (le i)
  simp only [row,e] at u
  exact concat u (constant _ [false])

theorem massTime (h : Family x l) : NatTime x (fun i => mass (l i)) := by
  simpa only [before,List.take_length] using prefixTime h h.1 (fun _ => le_rfl)

end ProjectedCensusFV2ExpressionList

#print axioms ProjectedCensusFV2ExpressionList.pick
#print axioms ProjectedCensusFV2ExpressionList.mass
#print axioms ProjectedCensusFV2ExpressionList.before
#print axioms ProjectedCensusFV2ExpressionList.Family
#print axioms ProjectedCensusFV2ExpressionList.shift
#print axioms ProjectedCensusFV2ExpressionList.before_next
#print axioms ProjectedCensusFV2ExpressionList.before_eq
#print axioms ProjectedCensusFV2ExpressionList.prefixTime
#print axioms ProjectedCensusFV2ExpressionList.massTime
