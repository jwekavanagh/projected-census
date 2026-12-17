module
public import Research.Combinatorics.ProjectedCensusFV2Transducer

/-! Eager schedule. Each occurrence in the projection family is charged
separately. Even on early success the budget includes all cutoffs. -/
@[expose] public section
namespace ProjectedCensusFV2Requests
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2WireAPI ProjectedCensusFV2WireBounds ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Transducer

abbrev Request := CNF × ℕ

def batch (m : ℕ) (hm : 1 < m) (s : Verifier) : List Request :=
  if width m < s.n then
    ((List.range (scale m ^ 4)).map fun i =>
      (smallQuery s.n s.o (i+1) s.gs,(i+1)*s.n)) ++
    ((dataFor m hm).family s.n).flatMap fun rows =>
      (List.range (2^rows.length)).map fun i =>
        (largeQuery s.n s.o (scale m ^ 3) (i+1) s.gs rows,scale m ^ 3*rows.length)
  else []

def ask (r : Request) := queryBits r.1 r.2

def requests (m : ℕ) (hm : 1 < m) (v : Verifier) (E : Enumerator) :=
  (List.range (m+1)).flatMap fun j => batch m hm (reached E m hm v j)

theorem flat {α β : Type} (xs : List α) (f : α → List β) (b : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ b) :
    (xs.flatMap f).length ≤ xs.length*b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih fun y hy => h y (by simp [hy])) (h x (by simp))

theorem batch_size (m : ℕ) (hm : 1 < m) (s : Verifier) (hn : s.n ≤ m) :
    (batch m hm s).length ≤ (b+q*k).val m := by
  unfold batch
  split
  · rw [List.length_append,List.length_map,List.length_range]
    obtain ⟨_,_,_,hq,hk⟩ := parameter_bounds m hm
    apply Nat.add_le_add (census_bounds m hm).2
    apply le_trans (flat _ _ (2^width m) ?_)
    · exact Nat.mul_le_mul ((family_bound m hm s.n).trans hq) hk
    · intro rows hr
      simp [(dataFor m hm).width s.n hn rows hr]
  · exact Nat.zero_le _

theorem size_spec (m : ℕ) (hm : 1 < m) (v : Verifier) (E : Enumerator)
    (hn : v.n ≤ m) (hg : v.gs.length ≤ m) :
    (requests m hm v E).length ≤ calls.val m ∧
    ∀ r ∈ requests m hm v E, (ask r).length ≤ wireSize.val m := by
  unfold requests
  constructor
  · apply le_trans (flat _ _ ((b+q*k).val m) ?_)
    · rw [List.length_range]; exact le_rfl
    · intro j hj
      exact batch_size m hm _ (trace_bound E m hm v hn hg j (Nat.le_of_lt_succ (List.mem_range.mp hj))).1
  intro r hr
  obtain ⟨j,hj,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨_,sm,lg⟩ := ProjectedCensusFV2WireBounds.trace E m hm v hn hg j
    (Nat.le_of_lt_succ (List.mem_range.mp hj))
  unfold batch at hr
  split at hr
  · rename_i wide
    rcases List.mem_append.mp hr with h | h
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact sm _ (List.mem_range.mp hi)
    · obtain ⟨rows,hrw,h⟩ := List.mem_flatMap.mp h
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      exact lg wide rows hrw _ (List.mem_range.mp hi)
  · simp at hr

end ProjectedCensusFV2Requests

#print axioms ProjectedCensusFV2Requests.batch
#print axioms ProjectedCensusFV2Requests.ask
#print axioms ProjectedCensusFV2Requests.requests
#print axioms ProjectedCensusFV2Requests.flat
#print axioms ProjectedCensusFV2Requests.batch_size
#print axioms ProjectedCensusFV2Requests.size_spec
