module
public import Research.Combinatorics.ProjectedCensusFV2Charges

/-! Precompute all replies once per batch. No oracle calls in the cached
witness step, even when a reply is used repeatedly. -/
@[expose] public section
namespace ProjectedCensusFV2Cache
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV2Fallback
open ProjectedCensusFV2WireAPI ProjectedCensusFV2WireBounds ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Requests ProjectedCensusFV2C

def memo (f : Word → Word) (rs : List Request) :=
  rs.map fun r => (ask r,readReply (f (ask r)))

def fetch (ys : List (Word × List Word)) : Enumerator :=
  fun cs d => (ys.lookup (queryBits cs d)).getD []

theorem hit (f : Word → Word) (rs : List Request) (r : Request) (hr : r ∈ rs) :
    fetch (memo f rs) r.1 r.2 = toCNF (adapt f) r.1 r.2 := by
  change ((memo f rs).lookup (ask r)).getD [] = readReply (f (ask r))
  induction rs with
  | nil => simp at hr
  | cons t ts ih =>
    by_cases h : ask r = ask t
    · simp [memo,h]
    · have ne : r ≠ t := fun g => h (congrArg ask g)
      have e := ih ((List.mem_cons.mp hr).resolve_left ne)
      simpa [memo,List.lookup,beq_eq_false_iff_ne.mpr h] using e

theorem flat_eq {α β : Type} (xs : List α) (f g : α → List β)
    (h : ∀ x ∈ xs, f x = g x) : xs.flatMap f = xs.flatMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,h x (by simp),ih (fun y hy => h y (by simp [hy]))]

def next (m : ℕ) (hm : 1 < m) (E : Enumerator) :=
  boundedWitnessStep E _ _ _ (dataFor m hm) (inverses (tables m) (width m))

theorem agree (m : ℕ) (hm : 1 < m) (s : Verifier) (E F : Enumerator)
    (h : ∀ r ∈ batch m hm s, E r.1 r.2 = F r.1 r.2) :
    next m hm E s = next m hm F s := by
  by_cases wide : width m < s.n
  · rw [batch,ite_eq_left wide] at h
    have sm : smallScan E s.n s.o (scale m^4) s.gs = smallScan F s.n s.o (scale m^4) s.gs := by
      unfold smallScan smallCandidates
      apply congrArg
      apply flat_eq
      intro i hi
      have e := h _ (List.mem_append_left _ (List.mem_map_of_mem hi))
      simp only at e
      rw [e]
    have lg : selectedPairs E s.n s.o (scale m^3) s.gs ((dataFor m hm).family s.n) =
        selectedPairs F s.n s.o (scale m^3) s.gs ((dataFor m hm).family s.n) := by
      apply flat_eq
      intro rows hr
      have recs : recordsFor E s.n s.o (scale m^3) s.gs rows =
          recordsFor F s.n s.o (scale m^3) s.gs rows := by
        apply flat_eq
        intro i hi
        have e := h _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨rows,hr,List.mem_map_of_mem hi⟩))
        simp only at e
        rw [e]
      simp only [pairsFor,selectedFor,recs]
      rfl
    simp only [next,boundedWitnessStep,dite_eq_left wide,sm,lg]
  · simp only [next,boundedWitnessStep,dite_eq_right wide]

def cached (m : ℕ) (hm : 1 < m) (f : Word → Word) (s : Verifier) :=
  let ys := memo f (batch m hm s)
  next m hm (fetch ys) s

theorem cached_eq (m : ℕ) (hm : 1 < m) (f : Word → Word) :
    cached m hm f = next m hm (toCNF (adapt f)) :=
  funext fun s => agree m hm s _ _ (hit f _)

end ProjectedCensusFV2Cache

#print axioms ProjectedCensusFV2Cache.memo
#print axioms ProjectedCensusFV2Cache.fetch
#print axioms ProjectedCensusFV2Cache.hit
#print axioms ProjectedCensusFV2Cache.flat_eq
#print axioms ProjectedCensusFV2Cache.next
#print axioms ProjectedCensusFV2Cache.agree
#print axioms ProjectedCensusFV2Cache.cached
#print axioms ProjectedCensusFV2Cache.cached_eq
