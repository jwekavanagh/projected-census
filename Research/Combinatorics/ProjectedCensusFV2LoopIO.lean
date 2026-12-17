module
public import Research.Combinatorics.ProjectedCensusFV2Iterations

@[expose] public section
namespace ProjectedCensusFV2LoopIO
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice
open ProjectedCensusFV2Repeat
open ProjectedCensusFV2SpliceSteps (hold emit)
variable {q k : ℕ} (M : Table q k)
open ProjectedCensusFV8C (encodeNat)

theorem initial (x : Word) : config q 0 (loaded k x) [] [] [] = start x := by
  unfold config start tapes loaded
  congr 1
  apply ProjectedCensusFV2Splice.ext
  · intro i
    rw [merge_left]
    have h : left 0 i = 0 ↔ i = 0 := by rw [Fin.ext_iff,Fin.ext_iff]; rfl
    simp [h]
  · rw [merge_mid]
    have h : mid k 0 ≠ 0 := by simp [mid,Fin.ext_iff]
    simp [h]
  · intro i
    rw [merge_right]
    have h : right k i ≠ 0 := by
      intro e
      have u : k+1+i.succ.val = 0 := congrArg Fin.val e
      omega
    simp [h]

theorem read_tick (b : Bool) (x c : Word) :
    tick (repeatTable M) (config q 0 (loaded k (b::x)) c [] []) =
      some (config q (if b then 0 else 1) (loaded k x) (push (if b then some true else none) c) [] []) := by
  simp only [tick,config,ctrl,ProjectedCensusFV2Repeat.control,work,tapes,merge_left,
    loaded,ite_true,List.head?_cons,Option.map_some,patches,counter,buffer,merge_mid,merge_right]
  congr 2
  apply ProjectedCensusFV2Splice.ext
  · intro i
    simp only [merge_left,ProjectedCensusFV2Repeat.pop,idle,work,loaded]
    by_cases h : i = 0
    · subst i; rfl
    · simp only [ite_eq_right h,hold]
  · simp only [merge_mid,emit]
  · intro i; simp only [merge_right,hold]

theorem read_count (n : ℕ) (x c : Word) :
    run (repeatTable M) (n+1) (config q 0 (loaded k (encodeNat n ++ x)) c [] []) =
      ready q k x (List.replicate n true ++ c) := by
  induction n generalizing c with
  | zero =>
    change run _ 1 (config q 0 (loaded k (false::x)) c [] []) = _
    rw [run,read_tick]; rfl
  | succ n ih =>
    rw [encodeNat,List.replicate_succ,List.cons_append,List.cons_append,run,read_tick,
      ← List.replicate_succ,List.replicate_succ']
    conv_rhs => rw [List.append_assoc,List.singleton_append]
    exact ih (true::c)

theorem output_tick (b : Bool) (x v : Word) :
    tick (repeatTable M) (config q 4 (loaded k (b::x)) [] [] v) =
      some (config q 4 (loaded k x) [] [] (b::v)) := by
  simp only [tick,config,ctrl,ProjectedCensusFV2Repeat.control,work,tapes,merge_left,
    loaded,ite_true,List.head?_cons,Option.map_some,patches,counter,buffer,merge_mid,merge_right]
  congr 2
  apply ProjectedCensusFV2Splice.ext
  · intro i
    simp only [merge_left,ProjectedCensusFV2Repeat.pop,idle,work,loaded]
    by_cases h : i = 0
    · subst i; rfl
    · simp only [ite_eq_right h,hold]
  · simp only [merge_mid,hold]
  · intro i; simp only [merge_right,hold]

theorem output (x v : Word) :
    run (repeatTable M) x.length (config q 4 (loaded k x) [] [] v) =
      config q 4 (loaded k []) [] [] (x.reverse ++ v) := by
  induction x generalizing v with
  | nil => rfl
  | cons b x ih =>
    rw [List.length_cons,run,output_tick,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih _
end ProjectedCensusFV2LoopIO

#print axioms ProjectedCensusFV2LoopIO.initial
#print axioms ProjectedCensusFV2LoopIO.read_tick
#print axioms ProjectedCensusFV2LoopIO.read_count
#print axioms ProjectedCensusFV2LoopIO.output_tick
#print axioms ProjectedCensusFV2LoopIO.output
