module
public import Research.Combinatorics.ProjectedCensusFV2SpliceSteps

@[expose] public section
namespace ProjectedCensusFV2Composition
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q r k l : ℕ}
open ProjectedCensusFV2Splice ProjectedCensusFV2SpliceSteps

variable (M : Table q k) (N : Table r l)

theorem before (s : State q k) (n : ℕ) :
    ∃ i ≤ n, run (chain M N) i (first r l s) = first r l (run M n s) := by
  induction n generalizing s with
  | zero => exact ⟨0,le_rfl,rfl⟩
  | succ n ih =>
    rw [run]
    cases h : tick M s with
    | none => exact ⟨0,Nat.zero_le _,rfl⟩
    | some t =>
      obtain ⟨i,le,e⟩ := ih t
      refine ⟨i+1,Nat.succ_le_succ le,?_⟩
      rw [run,begin_tick,h]
      exact e

theorem during (old : Stacks k) (src dst : Word) :
    run (chain M N) (src.length+1) (copying q r l old src dst) =
      last q old (start (src.reverse ++ dst)) := by
  induction src generalizing dst with
  | nil =>
    rw [List.length_nil,run,transfer_done]
    rfl
  | cons b src ih =>
    rw [List.length_cons,run,transfer_tick,List.reverse_cons,List.append_assoc,List.singleton_append]
    exact ih (b::dst)

theorem after (old : Stacks k) (s : State r l) (n : ℕ) :
    run (chain M N) n (last q old s) = last q old (run N n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,run,end_tick]
    cases tick N s with
    | none => rfl
    | some t => exact ih t

theorem length (n : ℕ) (x : Word) : (result M n x).length ≤ n := by
  rw [result,List.length_reverse]
  exact (length_run M n _).trans (by simp [start])

theorem compose (x : Word) (n t : ℕ) (h : Halted M n x) (g : Halted N t (result M n x))
    (u : ℕ) (le : n+1+(result M n x).length+1+t ≤ u) :
    Halted (chain M N) u x ∧ result (chain M N) u x = result N t (result M n x) := by
  obtain ⟨i,hi,e⟩ := before M N (start x) n
  rw [initial] at e
  let s := run M n (start x)
  have step : tick (chain M N) (first r l s) = some (copying q r l s.tapes s.rev []) := by
    rw [begin_tick,show tick M s = none from h]
  let v := i + (s.rev.length+1+1) + t
  have midrun : run (chain M N) v (start x) = last q s.tapes (run N t (start (result M n x))) := by
    unfold v
    rw [run_add,run_add,e,run,step]
    change run _ t (run _ (s.rev.length+1) (copying q r l s.tapes s.rev [])) = _
    rw [during,List.append_nil,after]
    rfl
  have stop : Halted (chain M N) v x := by
    rw [Halted,midrun,end_tick]
    unfold Halted at g
    rw [g]
    rfl
  have vl : v ≤ u := by
    rw [result,List.length_reverse] at le
    unfold v s
    omega
  obtain ⟨ok,eq⟩ := stable _ _ _ _ stop vl
  exact ⟨ok,eq.trans (by rw [result,midrun]; rfl)⟩

end ProjectedCensusFV2Composition

#print axioms ProjectedCensusFV2Composition.before
#print axioms ProjectedCensusFV2Composition.during
#print axioms ProjectedCensusFV2Composition.after
#print axioms ProjectedCensusFV2Composition.length
#print axioms ProjectedCensusFV2Composition.compose
