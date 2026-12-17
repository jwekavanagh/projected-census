module
public import Research.Combinatorics.ProjectedCensusFV2LexTime

@[expose] public section
namespace ProjectedCensusFV2CutoffTime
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
open ProjectedCensusFV8E (notE lexGuard shiftCNF shiftClause copyCNF censusQuery)
open ProjectedCensusFV8F (pairsAt equalBlock belowBits cutoffGuard cutoffCode allIndex allExpr
  orderAt projectionEq shiftRow smallGuard largeGuard)
open ProjectedCensusFV2MixedFold (tree fold Flags)
open ProjectedCensusFV2GuardTime (range)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV2BinaryInteger (halvesTime parity binary)
open ProjectedCensusFV2CoeffTime (leTime)
variable {a b p j : α → ℕ} {w : α → Word}
open ProjectedCensusFV2BooleanChain (fixed neg choose all same sameTime eqBlock)
open ProjectedCensusFV8 (readWire)

theorem congruent (l : List Expr) (e : Expr) (f g : ℕ → Bool)
    (h : ∀ j < l.length, f j = g j) : tree f l e = tree g l e := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [tree,tree,h l.length (by simp),ih (fun j hj => h j (by simp; omega))]

def terms (a n : ℕ) := (List.range n).map (fun j => notE (.input (a+j)))

theorem spec (a : ℕ) (w : Word) :
    belowBits a w = tree (readWire w.reverse) (terms a w.length) (.const false) := by
  induction w generalizing a with
  | nil => rfl
  | cons b w ih =>
    have e : terms a (w.length+1) = notE (.input a) :: terms (a+1) w.length := by
      unfold terms
      rw [List.range_succ_eq_map,List.map_cons,List.map_map,Nat.add_zero]
      congr 1
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply,show a+j.succ = a+1+j by omega]
    have len : (terms (a+1) w.length).length = w.length := by simp [terms]
    have eq : readWire (w.reverse ++ [b]) w.length = b := by
      simp [readWire]
    have same := congruent (terms (a+1) w.length) (.const false)
      (readWire (w.reverse ++ [b])) (readWire w.reverse) (by
        intro j hj
        rw [len] at hj
        unfold readWire
        rw [List.getElem?_append_left (by simpa using hj)])
    rw [belowBits,List.length_cons,e,tree,len,List.reverse_cons,eq,same,ih]
    cases b <;> rfl

theorem below (ha : NatTime x a) (hw : Poly x w) :
    ET x (fun i => belowBits (a i) (w i)) := by
  simp only [spec]
  apply fold _ _ (fixed false)
  · exact ProjectedCensusFV2BitTab.read (lift (ProjectedCensusFV2EntryTime.backwards hw))
      (params_spec x _).1
  · have len := thenRun hw (ProjectedCensusFV2UnaryMath.length _)
    apply range _ _ len
    exact neg (variableTime (plus _ _ (lift ha) (params_spec x (fun i => (w i).length)).1))

theorem time (ha : NatTime x a) (hp : NatTime x p) (hc : NatTime x k)
    (hpow : NatTime x (fun i => 2^p i)) :
    ET x (fun i => cutoffGuard (a i) (p i) (k i)) := by
  have e (i : α) : cutoffGuard (a i) (p i) (k i) =
      if decide (2^p i ≤ k i) then Expr.const true
      else belowBits (a i) (ProjectedCensusFV8G.word (p i) (k i)) := by
    unfold cutoffGuard cutoffCode
    simp only [decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  simp only [e]
  exact choose (leTime hpow hc) (fixed true) (below ha (binary hc hp))

end ProjectedCensusFV2CutoffTime

#print axioms ProjectedCensusFV2CutoffTime.congruent
#print axioms ProjectedCensusFV2CutoffTime.terms
#print axioms ProjectedCensusFV2CutoffTime.spec
#print axioms ProjectedCensusFV2CutoffTime.below
#print axioms ProjectedCensusFV2CutoffTime.time
