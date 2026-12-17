module
public import Research.Combinatorics.ProjectedCensusFV2Batches

/-! Charge candidate verification across all trace states, even after
a terminal state. The allowance covers both possible exhaustive scans. -/
@[expose] public section
namespace ProjectedCensusFV2Assessment
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G ProjectedCensusFV2C
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2DirectBounds ProjectedCensusFV2Requests
open ProjectedCensusFV2Exhaust ProjectedCensusFV2VerifiedEval
open ProjectedCensusFV2Transducer (Halted result)
open ProjectedCensusFV2Evaluator (machine)
open ProjectedCensusFV2WireCodec (Word)
open ProjectedCensusFV2Batches
open ProjectedCensusFV2Calls (sum_bound)
open ProjectedCensusFV2Charges (power dyadic plus)
open ProjectedCensusFV2ComparatorCost (times)

def single : Bound :=
  let n := ProjectedCensusFV2Envelope.input + gates
  2*(3*n+2+n*(6*n+12)+n+1)+1

def stageCost (E : Enumerator) (m : ℕ) (hm : 1 < m) (s : Verifier) :=
  ((planned E m hm s).map (cost s)).sum

def traceCost (E : CircuitList) (x : Word) :=
  if hm : 1 < budget x then
    match checked x with
    | none => 0
    | some v => ((List.range (v.n+1)).map fun j =>
        stageCost (toCNF E) _ hm (reached (toCNF E) _ hm v j)).sum
  else 0

def evalRate (a A N : ℕ) :=
  let n : Bound := 4*ProjectedCensusFV2Envelope.input+1
  let scan := exponent a (power (b*b) + exponent a A interfaceSize) n
  power (ProjectedCensusFV2Envelope.input+1) +
    (scan + power (cap N) + 1 + exponent a (power single) n)

theorem bounded (E : CircuitList) (a A : ℕ) (ha : 1 ≤ a)
    (reply : ReplyBound (toCNF E) a A) :
    ∃ U, ∀ x, traceCost E x ≤ clock a U x.length := by
  have no := eventual_no_fallback E a A ha reply
  obtain ⟨N,hN⟩ := uniform E no
  refine ⟨evalRate a A N,fun x => ?_⟩
  unfold traceCost
  split
  · rename_i hm
    cases hv : checked x with
    | none => exact Nat.zero_le _
    | some v =>
      obtain ⟨hn,hg,_⟩ := checked_sound x v hv
      let n : Bound := 4*ProjectedCensusFV2Envelope.input+1
      let m := budget x
      have le : v.n ≤ m := by unfold m budget; omega
      unfold evalRate
      dsimp only
      rw [← times]
      apply le_trans (sum_bound _ _ _ ?_)
      · apply Nat.mul_le_mul _ le_rfl
        rw [List.length_range]
        exact (Nat.succ_le_succ hn).trans (dyadic (ProjectedCensusFV2Envelope.input+1) _ _ ha)
      intro j hj
      have lt := Nat.le_of_lt_succ (List.mem_range.mp hj)
      let s := reached (toCNF E) m hm v j
      have sc := scan_bound _ a A ha reply m hm v le hg j (lt.trans le)
      have hd := ProjectedCensusFV2Batches.count _ m hm s _ (hN x v hv hm j lt)
      obtain ⟨ns,gs,_⟩ := trace_bound (toCNF E) m hm v le hg j (lt.trans le)
      have sz : s.n+s.gs.length ≤ m+gCap m := Nat.add_le_add ns gs
      rw [← times]
      apply le_trans (sum_bound _ _ (single.val m) ?_)
      · apply Nat.mul_le_mul
        · apply hd.trans
          exact (Nat.add_le_add (sc.trans (clock_transfer _ _ n x.length m le_rfl))
            (dyadic _ _ _ ha)).trans (plus _ _ _ _)
        · exact (dyadic single m a ha).trans (clock_transfer _ _ n x.length m le_rfl)
      intro w hw
      exact (cost_spec s w (planned_width _ _ _ _ w hw) _ sz).2
  · exact Nat.zero_le _

end ProjectedCensusFV2Assessment

#print axioms ProjectedCensusFV2Assessment.single
#print axioms ProjectedCensusFV2Assessment.stageCost
#print axioms ProjectedCensusFV2Assessment.traceCost
#print axioms ProjectedCensusFV2Assessment.evalRate
#print axioms ProjectedCensusFV2Assessment.bounded
