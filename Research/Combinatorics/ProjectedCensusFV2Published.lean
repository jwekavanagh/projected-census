module
public import Research.Combinatorics.ProjectedCensusFV2Manuscript

@[expose] public section
namespace ProjectedCensusFV2Published
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2Envelope (serialize reply_roundtrip reply_count clock)
open ProjectedCensusFV2WireAPI (readReply Singleton)
open ProjectedCensusFV2Masks (SAT feasible)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Principal (ThresholdModel PaddedModel)
open ProjectedCensusFV2Logarithm (LogComparable threshold growth dominate)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2FirstWitness (resultCode)

open ProjectedCensusFV2Manuscript (Enumeration toClock fromClock)
open ProjectedCensusFV2WitnessShortening (reconstructTime decision)
open ProjectedCensusFV2Choice (Selective)
open ProjectedCensusFV2TruthTable (TruthTable)

/-- Theorem 4.1 with a clock required only on valid circuit inputs. -/
theorem witness (a : ℕ) (ha : 1 ≤ a) (h : Enumeration a) :
    (∃ f : Word → Option Word, ∃ C : ℝ, 0 < C ∧
      Within (fun n => 2^threshold C a n) (fun x => resultCode (f x)) ∧
      ∀ x, (∀ w, f x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
        (f x = none ↔ ¬ SAT x)) ∧
    (∃ D C, 0 < C ∧ Within (fun n => 2^threshold C a n) D ∧ Decides D SAT) := by
  obtain ⟨q,k,A,M,t⟩ := toClock h
  exact ProjectedCensusFV2WitnessShortening.published ha t

/-- Theorem 2.3 with the explicit list requirement on all circuits. -/
theorem principal :
    (P = NP ↔ Enumeration 1) ∧ (Enumeration 1 ↔ LogComparable) ∧
    (LogComparable ↔ P = NP) ∧ (PaddedModel 1 → P = NP) := by
  have e : P = NP ↔ Enumeration 1 := by
    constructor
    · intro h
      exact ProjectedCensusFV2Manuscript.comparator le_rfl
        (.inl (ProjectedCensusFV2Logarithm.forward h))
    intro h
    obtain ⟨q,k,A,M,t⟩ := toClock h
    exact ProjectedCensusFV2Cook.collapse.mp (decision (reconstructTime t le_rfl))
  have t := ProjectedCensusFV2Principal.comparison
  exact ⟨e,e.symm.trans t,t.symm,fun h =>
    e.mpr (ProjectedCensusFV2Manuscript.comparator le_rfl (.inr h))⟩

theorem appendix (h : LogComparable ∨ PaddedModel 1) :
    Enumeration 1 ∧ ProjectedCensusFV2WitnessShortening.SearchTime 1 ∧ P = NP := by
  obtain ⟨T,N,c,f,_,hf,ok⟩ := ProjectedCensusFV2AppendixProof.forced h
  obtain ⟨g,⟨A,q,k,M,t⟩,l,s⟩ := ProjectedCensusFV2AppendixMachine.machine
    (N := N) (c := c) hf (fun m hm => ⟨T m,ok m hm⟩)
  have e : algorithm M 1 A = g := funext fun x => (t x).2
  have E : Enumerates M 1 A := ⟨fun _ _ _ => (t _).1,e.symm ▸ s⟩
  have u := reconstructTime E le_rfl
  exact ⟨fromClock E (e.symm ▸ l),u,ProjectedCensusFV2Cook.collapse.mp (decision u)⟩

end ProjectedCensusFV2Published

#print axioms ProjectedCensusFV2Published.witness
#print axioms ProjectedCensusFV2Published.principal
#print axioms ProjectedCensusFV2Published.appendix
