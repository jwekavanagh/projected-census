module
public import Research.Combinatorics.ProjectedCensusFV2RunInside

@[expose] public section
namespace ProjectedCensusFV2Reset
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice
open ProjectedCensusFV2Repeat
open ProjectedCensusFV2SpliceSteps (hold emit)
variable {q k : ℕ} (M : Table q k)
open ProjectedCensusFV2RunInside

theorem clear_tick (ts : Stacks k) (c z : Word) :
    tick (repeatTable M) (config q 2 ts c z []) =
      some (if ∀ j, (ts j).head? = none then config q 3 ts c z []
        else config q 2 (fun j => (ts j).tail) c z []) := by
  simp only [tick,config,ctrl,ProjectedCensusFV2Repeat.control,work,tapes,
    merge_left,merge_mid,merge_right,buffer,counter]
  split
  · simp only [Option.map_some,Function.comp_apply,hold]; rfl
  · simp only [Option.map_some,patches]
    congr 2
    apply ProjectedCensusFV2Splice.ext
    · intro i; simp only [merge_left]; rfl
    · simp only [merge_mid,hold]
    · intro i; simp only [merge_right,hold]

theorem clear (ts : Stacks k) (c z : Word) (n : ℕ) (le : ∀ i, (ts i).length ≤ n) :
    ∃ i ≤ n+1, run (repeatTable M) i (config q 2 ts c z []) =
      config q 3 (loaded k []) c z [] := by
  induction n using Nat.strong_induction_on generalizing ts with
  | ind n ih =>
    by_cases h : ∀ j, (ts j).head? = none
    · have e : ts = loaded k [] := by
        funext j
        simpa [loaded] using h j
      refine ⟨1,by omega,?_⟩
      rw [run,clear_tick,ite_eq_left h,e]
      rfl
    have pos : 0 < n := by
      by_contra! u
      apply h
      intro j
      have e : ts j = [] := List.length_eq_zero_iff.mp (by have := le j; omega)
      rw [e]; rfl
    obtain ⟨i,hi,e⟩ := ih (n-1) (by omega) (fun j => (ts j).tail)
      (by intro j; rw [List.length_tail]; have := le j; omega)
    refine ⟨i+1,by omega,?_⟩
    rw [run,clear_tick,ite_eq_right h]
    exact e

theorem fill_tick (b : Bool) (x c z : Word) :
    tick (repeatTable M) (config q 3 (loaded k x) c (b::z) []) =
      some (config q 3 (loaded k (b::x)) c z []) := by
  simp only [tick,config,ctrl,ProjectedCensusFV2Repeat.control,buffer,tapes,
    merge_right,List.head?_cons,counter,merge_mid,Option.map_some,patches]
  congr 2
  apply ProjectedCensusFV2Splice.ext
  · intro i
    simp only [merge_left,work,emit,loaded]
    split <;> rfl
  · simp only [merge_mid,hold]
  · intro i; simp only [merge_right]; rfl

theorem fill (x c z : Word) :
    run (repeatTable M) (z.length+1) (config q 3 (loaded k x) c z []) =
      ready q k (z.reverse ++ x) c := by
  induction z generalizing x with
  | nil =>
    have e : tick (repeatTable M) (config q 3 (loaded k x) c [] []) = some (ready q k x c) := by
      simp only [tick,config,ctrl,ProjectedCensusFV2Repeat.control,buffer,tapes,
        merge_right,List.head?_nil,Option.map_some,Function.comp_apply,hold]
      rfl
    rw [List.length_nil,run,e]; rfl
  | cons b z ih =>
    rw [List.length_cons,run,fill_tick,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _

end ProjectedCensusFV2Reset

#print axioms ProjectedCensusFV2Reset.clear_tick
#print axioms ProjectedCensusFV2Reset.clear
#print axioms ProjectedCensusFV2Reset.fill_tick
#print axioms ProjectedCensusFV2Reset.fill
