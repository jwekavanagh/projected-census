module
public import Research.Combinatorics.ProjectedCensusFV2FormulaCompiler

@[expose] public section
namespace ProjectedCensusFV2UnaryMaximum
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
open ProjectedCensusFV2CountedParser (Split stream suffix)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2GateClauses (clause form FormTime)
open ProjectedCensusFV2Original (verifier formula clauseExpr)
open ProjectedCensusFV2Masks (indexed)
open ProjectedCensusFV2FoldCompiler (tree fold)
open ProjectedCensusFV2ShortenTime (program)
variable {cs : α → CNF} {cl : α → Clause}

variable {v : α → List ℕ}

theorem maxTime (hn : NatTime x n) (hk : NatTime x k) :
    NatTime x (fun i => max (n i) (k i)) := by
  have e (i : α) : max (n i) (k i) = n i + (k i - n i) := by omega
  simp only [e]
  exact plus _ _ hn (diff hk hn)

def acc (v : List ℕ) (k t : ℕ) := (v.take t).foldr max k

theorem next (v : List ℕ) (k t : ℕ) (lt : t < v.length) :
    acc v k (t+1) = max (acc v k t) v[t] := by
  have e (l : List ℕ) : (l ++ [v[t]]).foldr max k = max (l.foldr max k) v[t] := by
    induction l with
    | nil => simp [max_comm]
    | cons a l ih => simp only [List.cons_append,List.foldr_cons,ih,max_assoc]
  unfold acc
  rw [List.take_add_one,List.getElem?_eq_getElem lt]
  exact e _

theorem cap (v : List ℕ) (k t : ℕ) :
    (encodeNat (acc v k t)).length ≤ (encodeNat k ++ codes v).length := by
  induction v generalizing t with
  | nil => simp [acc,codes,serialize]
  | cons a l ih =>
    cases t with
    | zero => simp [acc]
    | succ t =>
      have e : acc (a::l) k (t+1) = max a (acc l k t) := rfl
      have u := ih t
      rw [e]
      simp only [codes,List.map_cons,serialize,List.length_cons,entry_length,
        encodeNat,List.length_append,List.length_replicate,List.length_nil] at u ⊢
      omega

theorem time (hk : NatTime x k) (h : Poly x (fun i => codes (v i))) :
    NatTime x (fun i => (v i).foldr max (k i)) := by
  let st := fun i t => encodeNat (acc (v i) (k i) t)
  let n := fun i => (v i).length
  have len := ProjectedCensusFV2ParityCompile.count h
  have eq (i : α) : encodeNat ((v i).foldr max (k i)) = st i (n i) := by
    simp [st,n,acc]
  simp only [NatTime,eq]
  apply iterate n st _ len hk (concat hk h)
  · exact fun i t _ => cap (v i) (k i) t
  · obtain ⟨a,b⟩ := fields x n st
    have lt (p : Index n) : p.val.2 < (v p.val.1).length := p.property
    have u := ProjectedCensusFV2EncodedLoop.access (β := fun _ => ℕ)
      (fun p : Index n => v p.val.1) (fun _ => encodeNat) _ lt (context h) a
    simp only [st,fun p => next _ (k p.val.1) _ (lt p)]
    exact maxTime b u

end ProjectedCensusFV2UnaryMaximum

#print axioms ProjectedCensusFV2UnaryMaximum.maxTime
#print axioms ProjectedCensusFV2UnaryMaximum.acc
#print axioms ProjectedCensusFV2UnaryMaximum.next
#print axioms ProjectedCensusFV2UnaryMaximum.cap
#print axioms ProjectedCensusFV2UnaryMaximum.time
