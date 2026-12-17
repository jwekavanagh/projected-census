module
public import Research.Combinatorics.ProjectedCensusFV2Reset

@[expose] public section
namespace ProjectedCensusFV2Iterations
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Splice
open ProjectedCensusFV2Repeat
open ProjectedCensusFV2SpliceSteps (hold emit)
variable {q k : ℕ} (M : Table q k)
open ProjectedCensusFV8C (encodeNat)

open ProjectedCensusFV2RunInside ProjectedCensusFV2Reset

theorem cycle_run (x c : Word) (n : ℕ) (h : Halted M n x) :
    ∃ i ≤ x.length+4*n+4, run (repeatTable M) i (ready q k x (true::c)) =
      ready q k (result M n x) c := by
  obtain ⟨i,hi,e⟩ := returned M x c n h
  let s := run M n (start x)
  have le : ∀ j, (s.tapes j).length ≤ x.length+2*n := by
    intro j
    apply (growth M (start x) n j).trans
    simp only [start]
    split <;> simp
  obtain ⟨j,hj,f⟩ := clear M s.tapes c s.rev _ le
  have g : s.rev.length ≤ n := by simpa [s,start] using length_run M n (start x)
  refine ⟨i+j+(s.rev.length+1),by omega,?_⟩
  rw [run_add,run_add _ i j,e]
  change run _ _ (run _ j (config q 2 s.tapes c s.rev [])) = _
  rw [f,fill,List.append_nil]
  rfl

theorem cycles (n T B : ℕ) (s : ℕ → Word)
    (b : ∀ i ≤ n, (s i).length ≤ B)
    (h : ∀ i < n, Halted M T (s i) ∧ result M T (s i) = s (i+1)) :
    ∃ i ≤ n*(B+4*T+4), run (repeatTable M) i (ready q k (s 0) (List.replicate n true)) =
      ready q k (s n) [] := by
  induction n generalizing s with
  | zero => exact ⟨0,Nat.zero_le _,rfl⟩
  | succ n ih =>
    obtain ⟨a,e⟩ := h 0 (by omega)
    obtain ⟨i,hi,f⟩ := cycle_run M _ (List.replicate n true) T a
    rw [e] at f
    obtain ⟨j,hj,g⟩ := ih (fun i => s (i+1)) (fun i l => b _ (by omega))
      (fun i l => h _ (by omega))
    refine ⟨i+j,by rw [Nat.succ_mul]; have := b 0 (by omega); omega,?_⟩
    rw [run_add,List.replicate_succ,f]
    exact g
end ProjectedCensusFV2Iterations

#print axioms ProjectedCensusFV2Iterations.cycle_run
#print axioms ProjectedCensusFV2Iterations.cycles
