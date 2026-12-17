module
public import Research.Combinatorics.ProjectedCensusFV2PolyLoop

@[expose] public section
namespace ProjectedCensusFV2LiftTable
open ProjectedCensusFV2Transducer ProjectedCensusFV2Splice ProjectedCensusFV2WireCodec
open ProjectedCensusFV2PolyLoop
variable {q k Q K : ℕ}

def inject (h : k ≤ K) (i : Fin (k+1)) : Fin (K+1) := ⟨i.val,by omega⟩

def extend {α : Type} (k K : ℕ) (f : Bank k α) (z : α) : Bank K α :=
  fun i => if h : i.val < k+1 then f ⟨i.val,h⟩ else z

theorem restrict {α : Type} (h : k ≤ K) (f : Bank k α) (z : α) (i : Fin (k+1)) :
    extend k K f z (inject h i) = f i := by simp [extend,inject,i.isLt]

variable (M : Table q k) (h : k ≤ K) (p : Fin (q+1) → Fin (Q+1))

def embed (s : State q k) : State Q K := ⟨p s.label,extend k K s.tapes [],s.rev⟩

def op (i : Fin (q+1)) (t : Bank K Cell) : Answer Q K :=
  (M i (fun j => t (inject h j))).map fun (l,f,b) => (p l,extend k K f (none,none),b)

variable (N : Table Q K) (e : ∀ i, N (p i) = op M h p i)
include e

theorem step (s : State q k) :
    tick N (embed (K := K) p s) = (tick M s).map (embed p) := by
  simp only [tick,embed,e,op,restrict]
  cases M s.label (fun j => (s.tapes j).head?) with
  | none => rfl
  | some data =>
    obtain ⟨l,f,b⟩ := data
    simp only [Option.map_some,embed]
    congr 2
    funext i
    unfold extend
    split <;> rfl

theorem sim (n : ℕ) (s : State q k) :
    run N n (embed p s) = embed p (run M n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [run,run,step M h p N e]
    cases tick M s with
    | none => rfl
    | some t => exact ih t

theorem execute (x y : Word) (n u : ℕ)
    (enter : tick N (start x) = some (embed p (start (k := k) y)))
    (ok : Halted M n y) (le : n+1 ≤ u) :
    Halted N u x ∧ result N u x = result M n y := by
  have r : run N (n+1) (start x) = embed p (run M n (start y)) := by
    rw [run,enter]
    exact sim M h p N e _ _
  have stop : Halted N (n+1) x := by
    rw [Halted,r,step M h p N e,show tick M _ = none from ok]
    rfl
  obtain ⟨a,b⟩ := stable _ _ _ _ stop le
  exact ⟨a,b.trans (by rw [result,r]; rfl)⟩
end ProjectedCensusFV2LiftTable

#print axioms ProjectedCensusFV2LiftTable.inject
#print axioms ProjectedCensusFV2LiftTable.extend
#print axioms ProjectedCensusFV2LiftTable.restrict
#print axioms ProjectedCensusFV2LiftTable.embed
#print axioms ProjectedCensusFV2LiftTable.op
#print axioms ProjectedCensusFV2LiftTable.step
#print axioms ProjectedCensusFV2LiftTable.sim
#print axioms ProjectedCensusFV2LiftTable.execute
