module
public import Research.Combinatorics.ProjectedCensusFV2Nested

/-! The algorithm does not need to know the threshold N. Every actual
exhaustive branch has a polynomial candidate bound, even below N. -/
@[expose] public section
namespace ProjectedCensusFV2Exhaust
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G ProjectedCensusFV2C
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2DirectBounds ProjectedCensusFV2Requests

def overflow (E : Enumerator) (m : ℕ) (hm : 1 < m) (s : Verifier) :=
  2^(width m-1) < (selectedPairs E s.n s.o (scale m^3) s.gs
    ((dataFor m hm).family s.n)).length

def domain (s : Verifier) := (List.range (2^s.n)).map (word s.n)

theorem search_domain (s : Verifier) :
    bruteWitness s = firstAccepted (acceptB s.n s.o s.gs) (domain s) ∧
    (domain s).length = 2^s.n ∧ ∀ w ∈ domain s, w.length = s.n := by
  refine ⟨rfl,by simp [domain],?_⟩
  intro w hw
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
  exact word_length _ _

def cap (N : ℕ) : Bound :=
  let m := 4*ProjectedCensusFV2Envelope.input+1
  num (2^(4*N+1)) + (64*(m+2)^2)^4

theorem degree (N : ℕ) : (cap N).deg = 8 := rfl

theorem uniform (E : CircuitList) (h : NoFallback E) :
    ∃ N, ∀ x : List Bool, ∀ v, checked x = some v →
      ∀ hm : 1 < budget x, ∀ j ≤ v.n,
      let m := budget x
      let s := reached (toCNF E) m hm v j
      (s.n ≤ width m ∨ overflow (toCNF E) m hm s) →
      (domain s).length ≤ (cap N).val x.length := by
  obtain ⟨N,hN⟩ := h
  refine ⟨N,?_⟩
  intro x v hv hm j hj m s branch
  rw [(search_domain s).2.1]
  change 2^s.n ≤ 2^(4*N+1)+kCap m
  by_cases narrow : s.n ≤ width m
  · exact (Nat.pow_le_pow_right (by decide) narrow).trans
      ((parameter_bounds m hm).2.2.2.2.trans (Nat.le_add_left _ _))
  have small : x.length < N := by
    by_contra! large
    exact (Nat.not_lt_of_le (hN x large v hv hm j hj (Nat.lt_of_not_ge narrow))) (branch.resolve_left narrow)
  obtain ⟨hn,hg,_⟩ := checked_sound x v hv
  have le : v.n ≤ m := by unfold m budget; omega
  have bd : s.n ≤ m := (trace_bound (toCNF E) m hm v le hg j (hj.trans le)).1
  apply le_trans _ (Nat.le_add_right _ _)
  exact Nat.pow_le_pow_right (by decide) (by unfold m budget at bd; omega)

theorem small_list (E : Enumerator) (s : Verifier) (B R : ℕ)
    (h : ∀ b ≤ B, (E (smallQuery s.n s.o b s.gs) (b*s.n)).length ≤ R) :
    (smallCandidates E s.n s.o B s.gs).length ≤ B*(R*B) := by
  unfold smallCandidates
  apply le_trans (flat _ _ (R*B) ?_)
  · rw [List.length_range]
  intro i hi
  have le : i+1 ≤ B := List.mem_range.mp hi
  apply le_trans (flat _ _ B ?_) (Nat.mul_le_mul_right _ (h _ le))
  intro z _
  unfold replyWords
  split
  · simpa using le
  · exact Nat.zero_le _

theorem scan_bound (E : Enumerator) (a A : ℕ) (ha : 1 ≤ a) (cost : ReplyBound E a A)
    (m : ℕ) (hm : 1 < m) (v : Verifier) (hn : v.n ≤ m) (hg : v.gs.length ≤ m)
    (j : ℕ) (hj : j ≤ m) :
    let s := reached E m hm v j
    (smallCandidates E s.n s.o (scale m^4) s.gs).length ≤
      clock a (ProjectedCensusFV2Charges.power (b*b) + exponent a A interfaceSize) m := by
  intro s
  have sizes := (trace_bound E m hm v hn hg j hj).2.2.1
  have h (r : ℕ) (hr : r ≤ scale m^4) :=
    (cost (smallQuery s.n s.o r s.gs) (r*s.n)).trans
      (clock_transfer a A interfaceSize m _ (sizes r hr))
  apply (small_list E s _ _ h).trans
  rw [← Nat.mul_assoc,Nat.mul_right_comm,← ProjectedCensusFV2ComparatorCost.times]
  have le := (census_bounds m hm).2
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul le le).trans
    (ProjectedCensusFV2Charges.dyadic (b*b) m a ha))

end ProjectedCensusFV2Exhaust

#print axioms ProjectedCensusFV2Exhaust.overflow
#print axioms ProjectedCensusFV2Exhaust.domain
#print axioms ProjectedCensusFV2Exhaust.search_domain
#print axioms ProjectedCensusFV2Exhaust.cap
#print axioms ProjectedCensusFV2Exhaust.degree
#print axioms ProjectedCensusFV2Exhaust.uniform
#print axioms ProjectedCensusFV2Exhaust.small_list
#print axioms ProjectedCensusFV2Exhaust.scan_bound
