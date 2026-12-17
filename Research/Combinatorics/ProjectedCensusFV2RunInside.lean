module
public import Research.Combinatorics.ProjectedCensusFV2Repeat

@[expose] public section
namespace ProjectedCensusFV2RunInside
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice
open ProjectedCensusFV2Repeat
open ProjectedCensusFV2SpliceSteps (hold emit)
variable {q k : ℕ} (M : Table q k)

theorem work_eq (t : Ports k) : work t = fun i => t (left 0 i) := rfl

theorem simulate (c : Word) (s : State q k) :
    tick (repeatTable M) (inside c s) = some (match tick M s with
      | none => config q 2 s.tapes c s.rev []
      | some t => inside c t) := by
  simp only [tick,inside,sub,invoke,work_eq,counter,buffer,tapes,merge_left,merge_mid,merge_right]
  cases M s.label (fun j => (s.tapes j).head?) with
  | none =>
    simp only [Option.map_none,Option.map_some,config,tapes,Function.comp_apply,hold]
    rfl
  | some p =>
    obtain ⟨i,f,b⟩ := p
    simp only [Option.map_some,patches]
    congr 2
    apply ProjectedCensusFV2Splice.ext
    · intro j; simp only [merge_left]
    · simp only [merge_mid,hold]
    · intro j; simp only [merge_right,emit]

theorem run_inside (c : Word) (s : State q k) (n : ℕ) :
    ∃ i ≤ n, run (repeatTable M) i (inside c s) = inside c (run M n s) := by
  induction n generalizing s with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    rw [run]
    cases h : tick M s with
    | none => exact ⟨0,Nat.zero_le _,rfl⟩
    | some t =>
      obtain ⟨i,le,e⟩ := ih t
      refine ⟨i+1,Nat.succ_le_succ le,?_⟩
      rw [run,simulate,h]
      exact e

theorem call (x c : Word) :
    tick (repeatTable M) (ready q k x (true::c)) = some (inside c (start x)) := by
  simp only [tick,ready,config,ctrl]
  unfold ProjectedCensusFV2Repeat.control
  simp only [counter,tapes,merge_mid,List.head?_cons,
    Option.map_some,patches,inside,start,buffer,merge_right]
  congr 2
  apply ProjectedCensusFV2Splice.ext
  · intro j; simp only [merge_left,idle,work,hold]; rfl
  · simp only [merge_mid]; rfl
  · intro j; simp only [merge_right,hold]

theorem returned (x c : Word) (n : ℕ) (h : Halted M n x) :
    ∃ i ≤ n+2, run (repeatTable M) i (ready q k x (true::c)) =
      config q 2 (run M n (start x)).tapes c (run M n (start x)).rev [] := by
  obtain ⟨i,hi,e⟩ := run_inside M c (start x) n
  refine ⟨1+i+1,by omega,?_⟩
  rw [run_add,run_add,show run (repeatTable M) 1 (ready q k x (true::c)) = inside c (start x) by rw [run,call]; rfl]
  rw [e,run,simulate,show tick M (run M n (start x)) = none from h]
  rfl

theorem growth (s : State q k) (n : ℕ) (i : Fin (k+1)) :
    ((run M n s).tapes i).length ≤ (s.tapes i).length + 2*n := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    split
    · omega
    · rename_i t ht
      have h := ih t
      unfold tick at ht
      obtain ⟨⟨j,f,b⟩,_,rfl⟩ := Option.map_eq_some_iff.mp ht
      apply h.trans
      simp only [push,List.length_append,List.length_tail]
      cases (f i).1 <;> cases (f i).2 <;>
        simp only [Option.toList_some,Option.toList_none,List.length_singleton,List.length_nil] <;> omega

end ProjectedCensusFV2RunInside

#print axioms ProjectedCensusFV2RunInside.work_eq
#print axioms ProjectedCensusFV2RunInside.simulate
#print axioms ProjectedCensusFV2RunInside.run_inside
#print axioms ProjectedCensusFV2RunInside.call
#print axioms ProjectedCensusFV2RunInside.returned
#print axioms ProjectedCensusFV2RunInside.growth
