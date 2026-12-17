module
public import Research.Combinatorics.ProjectedCensusFV2VictimTime

@[expose] public section
namespace ProjectedCensusFV2TrimTime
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

def next (t : ℕ) (C : Cover) (xs : Group) :=
  if 2^t ≤ xs.length then xs.eraseIdx (victim t C xs) else xs

theorem succ (t : ℕ) (C : Cover) (n : ℕ) (xs : Group) :
    trim t C (n+1) xs = next t C (trim t C n xs) := by
  induction n generalizing xs with
  | zero => by_cases h : 2^t ≤ xs.length <;> simp [trim,next,h]
  | succ n ih =>
    rw [trim]
    split
    next le =>
      rw [ih,trim,ite_eq_left le]
    next lt =>
      rw [trim,ite_eq_right lt,next,ite_eq_right lt]

theorem bounded (t : ℕ) (C : Cover) (n : ℕ) (xs : Group) :
    (serialize (trim t C n xs)).length ≤ (serialize xs).length := by
  have sub : List.Sublist (trim t C n xs) xs := by
    induction n with
    | zero => simp [trim]
    | succ n ih =>
      rw [succ,next]
      split
      · exact (List.eraseIdx_sublist _ _).trans ih
      · exact ih
  rw [ProjectedCensusFV2ListScan.codec,ProjectedCensusFV2ListScan.codec]
  exact ((sub.flatMap emit).append_right _).length_le

theorem once (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (ht : NatTime x t) (pow : NatTime x (fun i => 2^t i)) (hg : Poly x (fun i => serialize (G i))) :
    Poly x (fun i => serialize (next (t i) (oracle f N c (s i) (t i)) (G i))) := by
  have v := ProjectedCensusFV2VictimTime.time hf N c hs ht pow hg
  apply splitTime (leTime pow (ProjectedCensusFV2ListScan.length G hg))
  · let r := (Subtype.val : {i // 2^t i ≤ (G i).length} → α)
    have e (i : {i // 2^t i ≤ (G i).length}) : 2^t i.val ≤ (G i.val).length := i.property
    simp only [Function.comp_def,next,e,ite_true]
    exact erase (reindex hg r) (reindex v r)
      (fun i => (ProjectedCensusFV2Short.victim_lt _ _ _).trans_le i.property)
  · have e (i : {i // ¬ 2^t i ≤ (G i).length}) : ¬ 2^t i.val ≤ (G i.val).length := i.property
    simp only [Function.comp_def,next,e,ite_false]
    exact reindex hg Subtype.val

theorem time (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (ht : NatTime x t) (pow : NatTime x (fun i => 2^t i)) (hg : Poly x (fun i => serialize (G i))) :
    Poly x (fun i => serialize (trim (t i) (oracle f N c (s i) (t i)) (G i).length (G i))) := by
  let n := fun i => (G i).length
  let a := fun i j => serialize (trim (t i) (oracle f N c (s i) (t i)) j (G i))
  apply iterate n a _ (ProjectedCensusFV2ListScan.length G hg) hg hg
    (fun _ _ _ => bounded _ _ _ _)
  simp only [a,succ]
  exact once hf N c (s := fun i : Index n => s i.val.1) (context hs)
    (context ht) (context pow) (ProjectedCensusFV2IterationData.fields x n a).2

end ProjectedCensusFV2TrimTime

#print axioms ProjectedCensusFV2TrimTime.next
#print axioms ProjectedCensusFV2TrimTime.succ
#print axioms ProjectedCensusFV2TrimTime.bounded
#print axioms ProjectedCensusFV2TrimTime.once
#print axioms ProjectedCensusFV2TrimTime.time
