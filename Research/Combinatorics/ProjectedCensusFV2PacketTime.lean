module
public import Research.Combinatorics.ProjectedCensusFV2SideRoom
public import Research.Combinatorics.ProjectedCensusFV2ReplyTime

@[expose] public section
namespace ProjectedCensusFV2PacketTime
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

theorem commonTime (N c : ℕ) (hs : Poly x (fun i => program (s i))) :
    NatTime x (fun i => common N c (s i)) := by
  have h := fields hs
  have a (n : ℕ) : NatTime x (fun _ => n) := constant _ _
  have u := plus _ _ (plus _ _ h.1 h.2.2.1) (a 2)
  have v := plus _ _ (plus _ _ (plus _ _ u (a N)) (a c)) (a 32)
  exact power _ (plus _ _ v (a (2*factor (input^20)))) 20

theorem one {v : α → Side} (hm : NatTime x m) (hj : NatTime x j)
    (hs : ∀ b, Poly x (fun i => program (v i b))) :
    Poly x (fun i => packet (m i) (j i) (v i)) := by
  have u (b : Bool) := thenRun
    (ProjectedCensusFV2ProgramEncode.time (s := fun i => v i b) (hs b)
      (k := fun _ => 0) (constant _ _)) (escape _)
  have len (b : Bool) := thenRun (u b) (ProjectedCensusFV2UnaryMath.length _)
  have d := diff hm (plus _ (fun _ => 1)
    (plus _ _ (plus _ _ (len false) (len true)) hj) (constant _ _))
  have z := ProjectedCensusFV2UnaryMath.replicate _ _ d (constant _ [false])
  have eq (n : ℕ) : (List.replicate n [false]).flatten = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,ih]; rfl
  simp only [eq] at z
  exact concat (u false) (concat (u true) (concat hj z))

theorem time (hm : NatTime x m) (ht : NatTime x t)
    (hs : ∀ b, Poly (params x t) (fun i =>
      program (S i.val.1 ⟨i.val.2,i.property⟩ b))) :
    Poly x (fun i => request (m i) (S i)) := by
  apply concat hm
  apply ProjectedCensusFV2ForcedTupleTime.list t _ ht
  exact one (v := fun i : Index t => S i.val.1 ⟨i.val.2,i.property⟩)
    (lift hm) (params_spec x t).1 hs

end ProjectedCensusFV2PacketTime

#print axioms ProjectedCensusFV2PacketTime.commonTime
#print axioms ProjectedCensusFV2PacketTime.one
#print axioms ProjectedCensusFV2PacketTime.time
