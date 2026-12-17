module
public import Research.Combinatorics.ProjectedCensusFV2BooleanChain

@[expose] public section
namespace ProjectedCensusFV2LexTime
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

def test (a b j : ℕ) :=
  if j%2 == 1 then same a b (j/2)
  else andE (notE (.input (a+j/2))) (.input (b+j/2))

def chain (a b p : ℕ) := (List.range (2*p)).map (test a b)

theorem next (a b p : ℕ) :
    chain a b (p+1) = test a b 0 :: test a b 1 :: chain (a+1) (b+1) p := by
  have e (j : ℕ) : test a b (j+2) = test (a+1) (b+1) j := by
    simp only [test,same,show (j+2)%2 = j%2 by omega,
      show a+(j+2)/2 = a+1+j/2 by omega,show b+(j+2)/2 = b+1+j/2 by omega]
  unfold chain
  rw [show 2*(p+1) = 2*p+1+1 by omega,List.range_succ_eq_map,List.range_succ_eq_map]
  simp only [List.map_cons,List.map_map,Function.comp_def,Nat.succ_eq_add_one,e]

theorem spec (a b p : ℕ) :
    lexGuard (pairsAt a b p) = tree (fun j => j%2 == 1) (chain a b p) (.const false) := by
  induction p generalizing a b with
  | zero => rfl
  | succ p ih =>
    rw [pairsAt,lexGuard,ih,next,tree,tree]
    have len : (chain (a+1) (b+1) p).length = 2*p := by simp [chain]
    rw [List.length_cons,len,show (2*p+1)%2 = 1 by omega,show (2*p)%2 = 0 by omega]
    rfl

theorem time (ha : NatTime x a) (hb : NatTime x b) (hp : NatTime x p) :
    ET x (fun i => lexGuard (pairsAt (a i) (b i) (p i))) := by
  simp only [spec]
  apply fold _ _ (fixed false)
  · exact parity (params_spec x _).1
  · have len := mul (fun _ => 2) _ (constant _ _) hp
    apply range _ _ len
    have u := (params_spec x (fun i => 2*p i)).1
    have t := halvesTime u
    exact choose (parity u) (sameTime (lift ha) (lift hb) t)
      (combine false false false true (neg (variableTime (plus _ _ (lift ha) t)))
        (variableTime (plus _ _ (lift hb) t)))

theorem order (hb : NatTime x b) (hp : NatTime x p) (hj : NatTime x j) :
    ET x (fun i => orderAt (b i) (p i) (j i)) := by
  have u := plus _ (fun _ => 1) hj (constant _ _)
  have v := choose (leTime hb u) (fixed true)
    (time (mul _ _ hj hp) (mul _ _ u hp) hp)
  have e (i : α) : orderAt (b i) (p i) (j i) =
      if decide (b i ≤ j i + 1) then Expr.const true
      else lexGuard (pairsAt (j i*p i) ((j i+1)*p i) (p i)) := by
    simp only [orderAt,decide_eq_true_eq]
    split_ifs <;> first | rfl | omega
  simp only [e]
  exact v

end ProjectedCensusFV2LexTime

#print axioms ProjectedCensusFV2LexTime.test
#print axioms ProjectedCensusFV2LexTime.chain
#print axioms ProjectedCensusFV2LexTime.next
#print axioms ProjectedCensusFV2LexTime.spec
#print axioms ProjectedCensusFV2LexTime.time
#print axioms ProjectedCensusFV2LexTime.order
