module
public import Research.Combinatorics.ProjectedCensusFV2ForcedMachine
public import Research.Combinatorics.ProjectedCensusFV2ArityBinary

@[expose] public section
namespace ProjectedCensusFV2ForcedSchedule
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
open ProjectedCensusFV2ForcedBits
variable {s : (i : α) → Batch (t i)}
open ProjectedCensusFV2JointQuery (Input predicate instanceBits test affine)
open ProjectedCensusFV2Masks (SAT)
open ProjectedCensusFV2JointSAT (Compiler bound truth)
open ProjectedCensusFV2Search (select vectors)
open ProjectedCensusFV2SeedList (pairs code)
open ProjectedCensusFV2Bridge (coordinates Inputs answer Comparator)
open ProjectedCensusFV2Appendix (field cap cap_spec)
open ProjectedCensusFV2Masks (Excludes)
open ProjectedCensusFV2Projection (truncate)
variable {k : α → ℕ}
open ProjectedCensusFV2ForcedCover (tuple reply cover)
open ProjectedCensusFV2ModulusTime (selectTime)
open ProjectedCensusFV2EveryTime (inputs)
variable {C : α → Comparator} {p : (i : α) → Bits (t i) × Bits (t i)}
open ProjectedCensusFV2ForcedTupleTime (Prepared move)
open ProjectedCensusFV2AffineFilter (passes formula filterTime)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2ModulusTime (Points outer inner)
open ProjectedCensusFV2ForcedResponse (Responsive moveC plain tagged)
open ProjectedCensusFV2Envelope (bits factor paddedLength log_transfer padding_room threshold_schedule)
open ProjectedCensusFV2ExactMachine (ArityTime)
open ProjectedCensusFV2Short (alphabet_bound)

open ProjectedCensusFV2ForcedMachine (HasCover machine)
open ProjectedCensusFV2AppendixSchedule (trials enough)
open ProjectedCensusFV2Masks (Threshold ExactAt threshold_adapter exact_adapter)
open ProjectedCensusFV2Logarithm (LogComparable growth)
open ProjectedCensusFV2JointSAT (exists_compiler)

def envelope (R : Compiler) : Bound :=
  num R.C * (input*(2*input+2)+12*input+12)^R.d

theorem thresholdCase (h : LogComparable) : HasCover := by
  obtain ⟨c,hc,q,l,B,M,cost,ok⟩ := h
  obtain ⟨R⟩ := exists_compiler
  let P := envelope R
  let A := Nat.ceil c
  let K := fun m => A*factor P*bits m+1
  apply machine R (fun _ => comparator M B) K 0 (8*(A*factor P+1))
  refine ⟨plus _ (fun _ => 1) (mul (fun _ => A*factor P) _ (constant _ _)
    (ProjectedCensusFV2WidthScan.width id)) (constant _ _),plain _ cost,?_⟩
  intro m _
  refine ⟨Nat.succ_pos _,?_,threshold_adapter _ _ _ ok _ _ ?_⟩
  · change 8*(A*factor P*bits m+1) ≤ bits m * (8*(A*factor P+1))
    rw [Nat.mul_comm (bits m),Nat.mul_assoc 8,Nat.add_mul,one_mul]
    have : 0 < bits m := Nat.succ_pos _
    omega
  · intro n hn
    have e := threshold_schedule P 1 A m _ (growth c hc 1) n hn
    simp only [pow_one] at e
    exact Nat.le_succ_of_le e

theorem exactCase (h : ProjectedCensusFV2ExactEnumeration.HasExact 1) : HasCover := by
  obtain ⟨K,A,N,q,l,B,M,t,g,cost,ok⟩ := h
  obtain ⟨R⟩ := exists_compiler
  let P := envelope R
  obtain ⟨n,room⟩ := padding_room P 1 A
  let H := (paddedLength P).val
  have u : NatTime encodeNat H :=
    power _ (plus id (fun _ => 2) (ident encodeNat) (constant _ _)) (P.deg+1)
  apply machine R (fun m => ProjectedCensusFV2TaggedTime.tagged (comparator M B) (H m))
    (K ∘ H) (n+N) (trials (paddedLength P) A)
  refine ⟨thenRun u (reindex t H),tagged cost u,?_⟩
  intro m big
  have hi : N ≤ H m := le_trans (by omega : N ≤ m+2) (Nat.le_self_pow (Nat.succ_ne_zero _) _)
  obtain ⟨pos,le⟩ := g _ hi
  refine ⟨pos,enough _ _ _ _ (Nat.le_succ_of_le (by simpa using le)),?_⟩
  have e := funext (ProjectedCensusFV2TaggedTime.same (comparator M B) (H m))
  rw [e]
  exact exact_adapter _ _ _ _ _ (ok _ hi) (room m (by omega) _ le)

end ProjectedCensusFV2ForcedSchedule

#print axioms ProjectedCensusFV2ForcedSchedule.envelope
#print axioms ProjectedCensusFV2ForcedSchedule.thresholdCase
#print axioms ProjectedCensusFV2ForcedSchedule.exactCase
