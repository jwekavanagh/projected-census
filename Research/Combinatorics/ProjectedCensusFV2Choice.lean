module
public import Research.Combinatorics.ProjectedCensusFV2Duplicate
public import Research.Combinatorics.ProjectedCensusFV2Flip
public import Research.Combinatorics.ProjectedCensusFV2Transfer

@[expose] public section
namespace ProjectedCensusFV2Choice
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer ProjectedCensusFV2Envelope
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2Selector

inductive Phase where
  | start
  | tag (side : Bool)
  | copy (side : Bool)
  | rest (side : Bool)
  deriving DecidableEq

def transition : Phase → Bool → Phase × Cell
  | .start,b => (.tag b,none)
  | .tag p,b => (if b then .copy p else .rest p,none)
  | .copy p,b => (.tag p,if p then some b else none)
  | .rest p,b => (.rest p,if p then none else some b)

def choose (p : Phase) := scan transition (fun _ => none) p

theorem choose_time : Time 1 (choose .start) := by
  apply ProjectedCensusFV2Stream.linear _ _ _
    [.start,.tag false,.tag true,.copy false,.copy true,.rest false,.rest true]
  intro p
  cases p <;> repeat' first | cases ‹Bool› | decide

theorem rest (b : Bool) (y : Word) : choose (.rest b) y = if b then [] else y := by
  unfold choose
  induction y with
  | nil => cases b <;> rfl
  | cons a y ih => cases b <;> simp [scan,transition,push,ih]

theorem pair (b : Bool) (x y : Word) :
    choose .start (b::(entry x ++ y)) = if b then x else y := by
  change choose (.tag b) (entry x ++ y) = _
  induction x with
  | nil => exact rest b y
  | cons a x ih =>
    unfold choose at *
    cases b <;> simp [entry,scan,transition,push,ih]

def PolyBinary (f : Word → Word → Word) :=
  ∃ g, Time 1 g ∧ ∀ x y, g (entry x ++ y) = f x y

def Selective (A : Language) := ∃ f, PolyBinary f ∧ Selects A f

theorem from_decision (A : Language) (h : P A) : Selective A := by
  obtain ⟨D,hd,ok⟩ := h
  let truth := fun x => (D x).headD false
  have ht (x) : D x = [truth x] := by
    obtain ⟨b,hb,_⟩ := ok x
    simp [truth,hb]
  have eq : A = fun x => truth x = true := by
    funext x
    obtain ⟨b,hb,iff⟩ := ok x
    simp [truth,hb,iff]
  refine ⟨chooseMember truth,?_,eq.symm ▸ reverse_selector truth⟩
  let f := D ∘ ProjectedCensusFV2Inclusion.fstWord
  have t := sequential 1 le_rfl _ _ ProjectedCensusFV2Inclusion.linear hd
  have u := ProjectedCensusFV2Duplicate.retain f t
  refine ⟨_,sequential 1 le_rfl _ _ u choose_time,fun x y => ?_⟩
  simp only [Function.comp_apply,f,ProjectedCensusFV2Inclusion.pair,ht,List.singleton_append,
    pair,chooseMember]

end ProjectedCensusFV2Choice

#print axioms ProjectedCensusFV2Choice.transition
#print axioms ProjectedCensusFV2Choice.choose
#print axioms ProjectedCensusFV2Choice.choose_time
#print axioms ProjectedCensusFV2Choice.rest
#print axioms ProjectedCensusFV2Choice.pair
#print axioms ProjectedCensusFV2Choice.PolyBinary
#print axioms ProjectedCensusFV2Choice.Selective
#print axioms ProjectedCensusFV2Choice.from_decision
