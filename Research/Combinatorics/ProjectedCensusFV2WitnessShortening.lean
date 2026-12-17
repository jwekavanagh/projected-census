module
public import Research.Combinatorics.ProjectedCensusFV2SearchMachine
public import Research.Combinatorics.ProjectedCensusFV2Cook
public import Research.Combinatorics.ProjectedCensusFV2Logarithm

@[expose] public section
namespace ProjectedCensusFV2WitnessShortening
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2Masks (SAT indexed formula_roundtrip)
open ProjectedCensusFV2Original (initial_bound budget checked verifier ValidWitness witness_sat reconstruct)
open ProjectedCensusFV2WireAPI (adapt)
open ProjectedCensusFV2EnumerationCall (padding ready)
open ProjectedCensusFV2PadMachine (padded consume)
open ProjectedCensusFV2PaddedEval (pad recover)
open ProjectedCensusFV2FirstWitness (resultCode)
open ProjectedCensusFV2Uniform (search)
open ProjectedCensusFV8D (CNF)
open ProjectedCensusFV8D (encodeCNF)
variable {q k a A : ℕ} {M : Table q k}

open ProjectedCensusFV2CanonicalTrace (solve)
open ProjectedCensusFV2SearchMachine (spec)
open ProjectedCensusFV2Logarithm (threshold clock_iff)
open ProjectedCensusFV2WireAPI (Singleton)

def SearchTime (a : ℕ) :=
  ∃ f : Word → Option Word, Time a (fun x => resultCode (f x)) ∧
    ∀ x, (∀ w, f x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (f x = none ↔ ¬ SAT x)

theorem decision (h : SearchTime a) : DTime a SAT := by
  obtain ⟨f,t,hf⟩ := h
  let b := fun x => !(decide (f x = none))
  refine ⟨fun x => [b x],consume t (ProjectedCensusFV2WordOps.negate
    (ProjectedCensusFV2CensusDispatch.empty (v := f) (ident _))),fun x => ⟨b x,rfl,?_⟩⟩
  simp [b,(hf x).2]

theorem reconstructTime (hM : Enumerates M a A) (ha : 1 ≤ a) : SearchTime a :=
  ⟨solve M a A,ProjectedCensusFV2SearchMachine.time hM ha,spec hM ha⟩

theorem lift (ha : 1 ≤ a) {f : Word → Word} (t : Time a f) (s : Singleton f) :
    SearchTime a := by
  obtain ⟨A,q,k,M,h⟩ := t
  have e : algorithm M a A = f := funext fun x => (h x).2
  exact reconstructTime (M := M) (A := A) ⟨fun _ _ _ => (h _).1,e.symm ▸ s⟩ ha

theorem published (ha : 1 ≤ a) (hM : Enumerates M a A) :
    (∃ f : Word → Option Word, ∃ C : ℝ, 0 < C ∧
      Within (fun n => 2^threshold C a n) (fun x => resultCode (f x)) ∧
      ∀ x, (∀ w, f x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
        (f x = none ↔ ¬ SAT x)) ∧
    (∃ D C, 0 < C ∧ Within (fun n => 2^threshold C a n) D ∧ Decides D SAT) := by
  have h := reconstructTime hM ha
  obtain ⟨D,t,d⟩ := decision h
  obtain ⟨f,u,v⟩ := h
  obtain ⟨C,p,b⟩ := (clock_iff a _).mp u
  obtain ⟨B,r,e⟩ := (clock_iff a _).mp t
  exact ⟨⟨f,C,p,b,v⟩,D,B,r,e,d⟩

end ProjectedCensusFV2WitnessShortening

#print axioms ProjectedCensusFV2WitnessShortening.SearchTime
#print axioms ProjectedCensusFV2WitnessShortening.decision
#print axioms ProjectedCensusFV2WitnessShortening.reconstructTime
#print axioms ProjectedCensusFV2WitnessShortening.lift
#print axioms ProjectedCensusFV2WitnessShortening.published
