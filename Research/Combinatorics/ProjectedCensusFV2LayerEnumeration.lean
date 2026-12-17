module
public import Research.Combinatorics.ProjectedCensusFV2LayerMachine
public import Research.Combinatorics.ProjectedCensusFV2ThresholdEnumeration

@[expose] public section
namespace ProjectedCensusFV2LayerEnumeration
open ProjectedCensusFV2Envelope (serialize bits reply_count reply_roundtrip)
open ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2WireCodec (Word encode)
open ProjectedCensusFV2WireAPI (Singleton readReply)
open ProjectedCensusFV2Bridge (arity answer coordinates translate)
open ProjectedCensusFV2Flip (HasComparator)
open ProjectedCensusFV2Logarithm (threshold growth clock_iff)
open ProjectedCensusFV2TupleClock (comparator)
open ProjectedCensusFV2LayerSpec (resultList included)
open ProjectedCensusFV2ThresholdEnumeration (Lists)
open ProjectedCensusFV2Masks (threshold_adapter)
open ProjectedCensusFV8G (Verifier)

theorem quantitative (a : ℕ) (ha : 1 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : HasComparator (threshold c a)) :
    ∃ f C, 0 < C ∧ Within (fun n => 2^threshold C a n) f ∧ Lists f ∧ Singleton f := by
  obtain ⟨q,k,B,M,cost,correct⟩ := h
  let A := Nat.ceil c
  let D := comparator M B
  obtain ⟨f,t,e⟩ := ProjectedCensusFV2LayerMachine.implement cost A a ha
  obtain ⟨C,pos,u⟩ := (clock_iff a f).mp t
  refine ⟨f,C,pos,u,?_,?_⟩
  · intro s d _
    refine ⟨_,e s d,?_,?_⟩
    · intro w hw
      simp only [resultList,ProjectedCensusFV2SortedGrow.ordered,Finset.mem_sort] at hw
      exact ProjectedCensusFV2E.decode_width _ _ _ hw
    · rintro rfl
      simp [resultList,ProjectedCensusFV2SortedGrow.ordered,ProjectedCensusFV2E.decode]
  · intro s d hd z hz unique
    rw [e,readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some]
    refine included s _ D (Nat.succ_pos _) (translate _ _ _ ?_) d hd z hz unique
    apply threshold_adapter _ _ _ correct
    intro n hn
    apply (growth c hc a n).trans
    apply Nat.le_succ_of_le
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    apply Nat.succ_le_succ
    exact Nat.le_of_lt_succ ((Nat.log2_lt (n := n+2) (by omega)).mpr
      (lt_of_le_of_lt (Nat.add_le_add_right hn 2) Nat.lt_log2_self))

end ProjectedCensusFV2LayerEnumeration

#print axioms ProjectedCensusFV2LayerEnumeration.quantitative
