module
public import Research.Combinatorics.ProjectedCensusFV2Transducer

/-! Convenient notation for real three-stack programs. Every instruction
below compiles to a single tick of the finite table model. -/
@[expose] public section
namespace ProjectedCensusFV2Triple
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer

inductive Action where
  | stay
  | pop
  | put (b : Bool)

def modify : Action → Word → Word
  | .stay,w => w
  | .pop,w => w.tail
  | .put b,w => b::w

def patch : Action → Cell → Patch
  | .stay,c => (c,none)
  | .pop,_ => (none,none)
  | .put b,c => (some b,c)

theorem apply_patch (a : Action) (w : Word) :
    push (patch a w.head?).1 (push (patch a w.head?).2 w.tail) = modify a w := by
  cases a <;> cases w <;> rfl

structure Frame (L : Type) where
  pc : L
  x : Word
  y : Word
  z : Word
  out : Word := []

abbrev Instr (L : Type) := L × Action × Action × Action × Cell
abbrev Code (L : Type) := L → Cell → Cell → Cell → Option (Instr L)

variable {L : Type} (T : Code L)

def step (s : Frame L) : Option (Frame L) :=
  (T s.pc s.x.head? s.y.head? s.z.head?).map fun (l,a,b,c,o) =>
    ⟨l,modify a s.x,modify b s.y,modify c s.z,push o s.out⟩

def Steps (n : ℕ) (s t : Frame L) : Prop :=
  ∃ k ≤ n, ((fun u => (step T u).getD u)^[k] s) = t

theorem one {s t : Frame L} (h : step T s = some t) : Steps T 1 s t := by
  exact ⟨1,le_rfl,by change (step T s).getD s = t; rw [h]; rfl⟩

theorem join {n m : ℕ} {s t u : Frame L} (h : Steps T n s t) (g : Steps T m t u) :
    Steps T (n+m) s u := by
  obtain ⟨i,hi,rfl⟩ := h
  obtain ⟨j,hj,e⟩ := g
  exact ⟨i+j,Nat.add_le_add hi hj,by rw [Nat.add_comm,Function.iterate_add_apply]; exact e⟩

theorem relax {n m : ℕ} {s t : Frame L} (h : Steps T n s t) (le : n ≤ m) :
    Steps T m s t := by
  obtain ⟨i,hi,e⟩ := h
  exact ⟨i,hi.trans le,e⟩

def triple {α : Type} (a b c : α) : Fin 3 → α := fun i =>
  if i = 0 then a else if i = 1 then b else c

variable [DecidableEq L] (first : L) (ls : List L)

def index (l : L) : Fin ((first::ls).length+1) :=
  ⟨(first::ls).idxOf l,Nat.lt_succ_of_le List.idxOf_le_length⟩

def number (s : Frame L) : State (first::ls).length 2 :=
  ⟨index first ls s.pc,triple s.x s.y s.z,s.out⟩

def compile : Table (first::ls).length 2 := fun i top =>
  (T (((first::ls)[i.val]?).getD first) (top 0) (top 1) (top 2)).map fun (l,a,b,c,o) =>
    (index first ls l,triple (patch a (top 0)) (patch b (top 1)) (patch c (top 2)),o)

theorem simulate (all : ∀ l, l ∈ first::ls) (s : Frame L) :
    tick (compile T first ls) (number first ls s) = (step T s).map (number first ls) := by
  have h : (first::ls)[(index first ls s.pc).val]? = some s.pc := by
    unfold index
    rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr (all s.pc)),List.getElem_idxOf]
  simp only [tick,compile,number,h,step]
  change Option.map _ (Option.map _ (T s.pc s.x.head? s.y.head? s.z.head?)) = _
  cases T s.pc s.x.head? s.y.head? s.z.head? with
  | none => rfl
  | some p =>
    obtain ⟨l,a,b,c,o⟩ := p
    simp only [Option.map_some]
    congr 2
    funext i
    fin_cases i <;> exact apply_patch _ _

theorem start_eq (x : Word) :
    number first ls ⟨first,x,[],[],[]⟩ = start x := by
  unfold number start
  congr 1
  · apply Fin.ext
    simp [index]
  · funext i
    fin_cases i <;> rfl

theorem runs (all : ∀ l, l ∈ first::ls) (s : Frame L) (n : ℕ) :
    run (compile T first ls) n (number first ls s) =
      number first ls ((fun u => (step T u).getD u)^[n] s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_add _ n 1,ih,Function.iterate_succ_apply']
    rw [run,simulate _ _ _ all]
    cases step T _ <;> rfl

theorem finish (all : ∀ l, l ∈ first::ls) (x : Word) (s : Frame L) (n : ℕ)
    (h : Steps T n ⟨first,x,[],[],[]⟩ s) (hs : step T s = none) :
    Halted (compile T first ls) n x ∧ result (compile T first ls) n x = s.out.reverse := by
  obtain ⟨i,hi,e⟩ := h
  have done : run (compile T first ls) i (start x) = number first ls s := by
    rw [← start_eq first ls,runs _ _ _ all,e]
  have stop : Halted (compile T first ls) i x := by
    rw [Halted,done,simulate _ _ _ all,hs]
    rfl
  obtain ⟨u,v⟩ := stable _ _ _ _ stop hi
  exact ⟨u,v.trans (by rw [result,done]; rfl)⟩

end ProjectedCensusFV2Triple

#print axioms ProjectedCensusFV2Triple.modify
#print axioms ProjectedCensusFV2Triple.patch
#print axioms ProjectedCensusFV2Triple.apply_patch
#print axioms ProjectedCensusFV2Triple.Frame
#print axioms ProjectedCensusFV2Triple.step
#print axioms ProjectedCensusFV2Triple.Steps
#print axioms ProjectedCensusFV2Triple.one
#print axioms ProjectedCensusFV2Triple.join
#print axioms ProjectedCensusFV2Triple.relax
#print axioms ProjectedCensusFV2Triple.triple
#print axioms ProjectedCensusFV2Triple.index
#print axioms ProjectedCensusFV2Triple.number
#print axioms ProjectedCensusFV2Triple.compile
#print axioms ProjectedCensusFV2Triple.simulate
#print axioms ProjectedCensusFV2Triple.start_eq
#print axioms ProjectedCensusFV2Triple.runs
#print axioms ProjectedCensusFV2Triple.finish
