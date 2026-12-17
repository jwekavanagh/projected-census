module
public import Research.Combinatorics.ProjectedCensusFV2TrimTime
public import Research.Combinatorics.ProjectedCensusFV2CensusDispatch

@[expose] public section
namespace ProjectedCensusFV2PivotalTime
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
open ProjectedCensusFV2Tuple (index index_spec)
open ProjectedCensusFV2GroupCover (labels oracle)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2ListScan (strip pack)
variable {l : α → List Word} {L : (i : α) → List (Bits (t i))}
open ProjectedCensusFV2PrefixSlice (takeList takeWord erase)
open ProjectedCensusFV2Omission (tag tagTime)
open ProjectedCensusFV2IterationData (inputAt iterate context)
open ProjectedCensusFV2StepCases (splitTime)

open ProjectedCensusFV2FirstWitness (resultCode accepts)
open ProjectedCensusFV2Short (search output)
open ProjectedCensusFV8E (firstAccepted)

theorem double (hl : Poly x (fun i => serialize (l i))) :
    Poly x (fun i => serialize (grow (l i))) := by
  have a (b : Bool) : each x (fun _ w => emit (w ++ [b])) :=
    concat (constant _ [true]) (thenRun (concat (element x) (constant _ [b])) (escape _))
  apply pack
  simp only [data,grow,List.flatMap_assoc,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact loop l _ hl (concat (a false) (a true))

theorem stages (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (ht : NatTime x t) (pos : ∀ i, 0 < t i) (pow : NatTime x (fun i => 2^t i)) :
    Poly x (fun i => serialize (prefixes (t i) (oracle f N c (s i) (t i)) (s i).n)) := by
  let n := fun i => (s i).n
  let C := fun i => oracle f N c (s i) (t i)
  let a := fun i j => serialize (prefixes (t i) (C i) j)
  have hn := (fields hs).1
  have two : NatTime x (fun _ => 2) := constant _ _
  have h := plus _ (fun _ => 1) (mul _ _ pow (plus _ _ (mul _ _ two hn) two)) (constant _ _)
  apply iterate n a _ hn (constant _ (serialize [[]])) h
  · intro i j hj
    have le := (ProjectedCensusFV2Short.cap _ (pos i) (C i) j).le
    apply (ProjectedCensusFV2TupleClock.length_le _ (n i)
      (fun _ hw => (ProjectedCensusFV2Short.widths _ _ _ _ hw).trans_le hj)).trans
    simp only [encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _).trans (Nat.le_succ _)
  · simp only [a,prefixes]
    exact ProjectedCensusFV2TrimTime.time hf N c (s := fun i : Index n => s i.val.1)
      (context hs) (context ht) (context pow)
      (double (ProjectedCensusFV2IterationData.fields x n a).2)

theorem project {w : α → Option Word} (hw : Poly x (fun i => resultCode (w i))) (hd : NatTime x d) :
    Poly x (fun i => serialize (((w i).map (List.take (d i))).toList)) := by
  have t := takeWord (thenRun hw (ProjectedCensusFV2SkipBits.tail _)) hd
  have v := concat (constant _ [true]) (concat (thenRun t (escape _)) (constant _ [false]))
  have e (i : α) : serialize (((w i).map (List.take (d i))).toList) =
      if decide (w i = none) then [false] else
        [true] ++ (entry ((resultCode (w i)).tail.take (d i)) ++ [false]) := by
    cases w i <;> rfl
  simp only [e]
  exact conditional (ProjectedCensusFV2CensusDispatch.empty hw) (constant _ _) v

theorem time (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (ht : NatTime x t) (pos : ∀ i, 0 < t i) (pow : NatTime x (fun i => 2^t i))
    (hd : NatTime x d) :
    Poly x (fun i => serialize (output (s i).n (t i) (d i)
      (accepts (s i)) (oracle f N c (s i) (t i)))) := by
  have eq (a : Word → Bool) (l : List Word) : l.find? a = firstAccepted a l := by
    induction l with
    | nil => rfl
    | cons w l ih => cases h : a w <;> simp [List.find?,firstAccepted,h,ih]
  simp only [output,ProjectedCensusFV2Short.search,eq]
  exact project (ProjectedCensusFV2FirstWitness.time hs (stages hf N c hs ht pos pow)) hd

end ProjectedCensusFV2PivotalTime

#print axioms ProjectedCensusFV2PivotalTime.double
#print axioms ProjectedCensusFV2PivotalTime.stages
#print axioms ProjectedCensusFV2PivotalTime.project
#print axioms ProjectedCensusFV2PivotalTime.time
