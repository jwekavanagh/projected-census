module
public import Research.Combinatorics.ProjectedCensusFV2Tail
public import Research.Combinatorics.ProjectedCensusFV2SATinNP
public import Research.Combinatorics.ProjectedCensusFV2TupleClock

/-! Theorem 2.3, (i) implies (iii). A polynomial SAT machine is used
only once per tuple. The comparator also handles empty tuples. -/
@[expose] public section
namespace ProjectedCensusFV2Flip
open ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Envelope ProjectedCensusFV2Bridge ProjectedCensusFV2Masks
open ProjectedCensusFV2Tail ProjectedCensusFV2Carry ProjectedCensusFV2TupleClock

def convert (D : FunctionOnBits) (x : Word) := finish (carry D x.tail)

theorem convert_time (D : FunctionOnBits) (h : Time 1 D) : Time 1 (convert D) :=
  sequential 1 le_rfl _ _ (sequential 1 le_rfl _ _ tail_time (poly D h)) finish_time

theorem nonempty (D : FunctionOnBits) (x : Word) (xs : Inputs) (b : Bool)
    (hb : D x = [b]) :
    convert D (serialize (x::xs)) = (!b)::List.replicate xs.length false := by
  rw [convert,serialize,List.tail_cons,pair,hb,List.singleton_append,flip_bit]

theorem output_length (D : FunctionOnBits) (h : Decides D SAT) (xs : Inputs) :
    (convert D (serialize xs)).length = xs.length := by
  cases xs with
  | nil =>
    obtain ⟨b,e,_⟩ := h []
    change (finish (D [] ++ [])).length = 0
    rw [e]
    cases b <;> rfl
  | cons x xs =>
    obtain ⟨b,e,_⟩ := h x
    rw [nonempty _ _ _ _ e,List.length_cons,List.length_cons,List.length_replicate]

def HasComparator (g : ℕ → ℕ) :=
  ∃ q k C, ∃ M : Table q k, Costed M C ∧
    Threshold g (fun i v => v i) (answer (comparator M C))

theorem from_decision (h : P SAT) (g : ℕ → ℕ) (positive : ∀ n, 1 ≤ g n) :
    HasComparator g := by
  obtain ⟨D,hd,ok⟩ := h
  obtain ⟨C,q,k,M,hM⟩ := convert_time D hd
  have out (xs : Inputs) : algorithm M 1 C (serialize xs) = convert D (serialize xs) :=
    (hM _).2
  refine ⟨q,k,C,M,fun xs => ⟨(hM _).1,by rw [out,output_length D ok]⟩,?_⟩
  intro xs len eq
  cases xs with
  | nil => have := (positive _).trans len; simp at this
  | cons x xs =>
    obtain ⟨b,e,hb⟩ := ok x
    have ne := (eq 0 (by simp)).trans hb.symm
    simp only [answer,show 0 < (x::xs).length by simp,↓reduceDIte,comparator,
      out,nonempty D x xs b e,List.getElem?_cons_zero,Option.getD_some] at ne
    cases b <;> simp at ne

theorem principal (eq : P = NP) (g : ℕ → ℕ) (positive : ∀ n, 1 ≤ g n) :
    HasComparator g :=
  from_decision (ProjectedCensusFV2SATinNP.decision eq) g positive

end ProjectedCensusFV2Flip

#print axioms ProjectedCensusFV2Flip.convert
#print axioms ProjectedCensusFV2Flip.convert_time
#print axioms ProjectedCensusFV2Flip.nonempty
#print axioms ProjectedCensusFV2Flip.output_length
#print axioms ProjectedCensusFV2Flip.HasComparator
#print axioms ProjectedCensusFV2Flip.from_decision
#print axioms ProjectedCensusFV2Flip.principal
