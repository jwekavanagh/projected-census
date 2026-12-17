module
public import Research.Combinatorics.ProjectedCensusFV2GroupExpr

@[expose] public section
namespace ProjectedCensusFV2GroupTime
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV8 (wellFormed_append run run_append run_length readWire)
open ProjectedCensusFV8C (Expr eval bounded compile size andE orE compile_length compile_eval
  compile_valid eval_congr eval_and run_preserves size_pos bounded_mono)
open ProjectedCensusFV2ForcedBits (Batch Side Fits packet stream Forced)
open ProjectedCensusFV2Short (Group Live)
open ProjectedCensusFV2Predicate (select select_spec matchExpr)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV2ExpressionTime (ET combine variableTime literal)
open ProjectedCensusFV2ConvolutionTime (diff)
variable {s : α → Verifier} {e : α → Expr} {G : α → Group} {n d : α → ℕ}
open ProjectedCensusFV2Envelope (bits factor log_transfer)
open ProjectedCensusFV2SideCircuit (extend guardExpr)
open ProjectedCensusFV2SideRoom (base common room)
open ProjectedCensusFV2ForcedMachine (request Valid)
open ProjectedCensusFV2WireAPI (readReply)
open ProjectedCensusFV2Envelope (reply_roundtrip)
variable {S : (i : α) → Batch (t i)}
open ProjectedCensusFV2FoldCompiler (tree fold)
open ProjectedCensusFV2WidthScan (remn)
open ProjectedCensusFV2Short (Cover Correct omitted victim trim prefixes grow)
open ProjectedCensusFV2BooleanChain (choose)
open ProjectedCensusFV2PacketTime (commonTime)
variable {f : Word → Word}
open ProjectedCensusFV2GroupExpr (term group)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2BinaryInteger (binary)

theorem atBit (n j : ℕ) : n.testBit j = (remn n j % 2 == 1) := by
  induction j generalizing n with
  | zero => simp [Nat.testBit,remn]
  | succ j ih =>
    rw [← ProjectedCensusFV2BinaryInteger.shift,← ih]
    simp [Nat.testBit,Nat.shiftRight_eq_div_pow,pow_succ',Nat.div_div_eq_div_mul]

theorem indexBit (hn : NatTime x n) (hj : NatTime x j) :
    BitTime x (fun i => (n i).testBit (j i)) := by
  have u := binary hn (plus _ (fun _ => 1) hj (constant _ _))
  simpa only [atBit,ProjectedCensusFV2BinaryInteger.cons,List.getElem?_cons_zero,Option.getD_some]
    using read u (n := fun _ => 0) (constant _ _)

theorem matchTime (hn : NatTime x n) (hu : Poly x u) :
    ET x (fun i => matchExpr (n i) (u i)) := by
  have len := thenRun hu (ProjectedCensusFV2UnaryMath.length _)
  have e := choose (leTime len hn)
    (ProjectedCensusFV2GuardTime.time (k := fun _ => 0) (constant _ _) hu)
    (literal (b := fun _ => false) (constant _ _))
  simpa only [matchExpr,decide_eq_true_eq] using e

theorem time (hn : NatTime x n) (hg : Poly x (fun i => serialize (G i)))
    (hj : NatTime x j) (b : Bool) : ET x (fun i => group (n i) (G i) (j i) b) := by
  let d := fun i => (G i).length
  have u := (params_spec x d).1
  have t := thenRun (concat u (lift hg))
    (ProjectedCensusFV2ListAccess.get (fun a : Index d => G a.val.1) (fun a => a.val.2)
      (fun a => a.property))
  apply fold _ _ _ _ _ (literal (b := fun _ => false) (constant _ _))
  apply ProjectedCensusFV2GuardTime.range d _ (ProjectedCensusFV2ListScan.length G hg)
  simp only [term,fun a : Index d => List.getElem?_eq_getElem
    (show a.val.2 < (G a.val.1).length from a.property),Option.getD_some]
  exact choose (logic (· == ·) _ (fun _ => b) (indexBit u (lift hj)) (constant _ _))
    (matchTime (lift hn) t) (literal (b := fun _ => false) (constant _ _))

end ProjectedCensusFV2GroupTime

#print axioms ProjectedCensusFV2GroupTime.atBit
#print axioms ProjectedCensusFV2GroupTime.indexBit
#print axioms ProjectedCensusFV2GroupTime.matchTime
#print axioms ProjectedCensusFV2GroupTime.time
