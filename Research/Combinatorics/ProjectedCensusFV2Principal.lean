module
public import Research.Combinatorics.ProjectedCensusFV2WitnessShortening
public import Research.Combinatorics.ProjectedCensusFV2ArityBinary
public import Research.Combinatorics.ProjectedCensusFV2PolyEnumerator
public import Research.Combinatorics.ProjectedCensusFV2SelectiveComparator

@[expose] public section
namespace ProjectedCensusFV2Principal
open ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2Masks (SAT ExactAt)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2Bridge (answer)
open ProjectedCensusFV2Logarithm (threshold LogComparable clock_iff)
open ProjectedCensusFV2Flip (HasComparator)
open ProjectedCensusFV2WitnessShortening (SearchTime decision reconstructTime)
open ProjectedCensusFV2TruthTable (TruthTable)
open ProjectedCensusFV2Choice (Selective)

def PolynomialEnumeration := ∃ q k A, ∃ M : Table q k, Enumerates M 1 A

def ThresholdModel (a : ℕ) := ∃ c : ℝ, 0 < c ∧ HasComparator (threshold c a)

def PaddedModel (a : ℕ) :=
  ∃ K : ℕ → ℕ, ∃ N : ℕ, ProjectedCensusFV2ArityBinary.Computes K ∧
    (∃ c : ℝ, 0 < c ∧ ∀ H ≥ N, 1 ≤ K H ∧
      (K H : ℝ) ≤ c*(ProjectedCensusFV2Logarithm.log H)^a) ∧
    ∃ q k B, ∃ M : Table q k, Costed M B ∧
      ∀ H ≥ N, ExactAt H (K H) (fun i v => v i) (answer (comparator M B))

theorem search (a : ℕ) (ha : 1 ≤ a) (h : ThresholdModel a ∨ PaddedModel a) : SearchTime a := by
  rcases h with ⟨c,p,h⟩ | ⟨K,N,t,⟨c,p,g⟩,q,k,B,M,b,ok⟩
  · obtain ⟨f,t,_,s⟩ := ProjectedCensusFV2ThresholdEnumeration.thresholdCase a ha c p h
    exact ProjectedCensusFV2WitnessShortening.lift ha t s
  · obtain ⟨f,C,hC,u,_,s⟩ := ProjectedCensusFV2ArityBinary.published K a N ha t c p g b ok
    exact ProjectedCensusFV2WitnessShortening.lift ha ((clock_iff a _).mpr ⟨C,hC,u⟩) s

/-- Theorem 2.4. The time constant and deciding machine may depend on the language. -/
theorem quantitative (a : ℕ) (ha : 1 ≤ a) (h : ThresholdModel a ∨ PaddedModel a) :
    ∀ L, NP L → ∃ D C, 0 < C ∧ Within (fun n => 2^threshold C a n) D ∧ Decides D L := by
  intro L hL
  obtain ⟨D,t,d⟩ := ProjectedCensusFV2Cook.quasi a ha (decision (search a ha h)) L hL
  obtain ⟨C,p,u⟩ := (clock_iff a D).mp t
  exact ⟨D,C,p,u,d⟩

theorem enumeration : P = NP ↔ PolynomialEnumeration := by
  constructor
  · intro h
    obtain ⟨q,k,A,M,t,_⟩ := ProjectedCensusFV2PolyEnumerator.principal h
    exact ⟨q,k,A,M,t⟩
  · rintro ⟨q,k,A,M,t⟩
    exact ProjectedCensusFV2Cook.collapse.mp (decision (reconstructTime t le_rfl))

theorem comparison : P = NP ↔ LogComparable :=
  ⟨ProjectedCensusFV2Logarithm.forward,fun h =>
    ProjectedCensusFV2Cook.collapse.mp (decision (search 1 le_rfl (.inl h)))⟩

/-- Theorem 2.3, including the separate padded implication. -/
theorem principal :
    (P = NP ↔ PolynomialEnumeration) ∧ (PolynomialEnumeration ↔ LogComparable) ∧
    (LogComparable ↔ P = NP) ∧ (PaddedModel 1 → P = NP) :=
  ⟨enumeration,enumeration.symm.trans comparison,comparison.symm,fun h =>
    ProjectedCensusFV2Cook.collapse.mp (decision (search 1 le_rfl (.inr h)))⟩

/-- Corollary 2.5. -/
theorem selective : (∃ A, Selective A ∧ TruthTable SAT A) ↔ P = NP := by
  refine ⟨?_,ProjectedCensusFV2TruthTable.corollary⟩
  rintro ⟨A,s,h⟩
  exact comparison.mpr (ProjectedCensusFV2SelectiveComparator.transfer A s h)

end ProjectedCensusFV2Principal

#print axioms ProjectedCensusFV2Principal.PolynomialEnumeration
#print axioms ProjectedCensusFV2Principal.ThresholdModel
#print axioms ProjectedCensusFV2Principal.PaddedModel
#print axioms ProjectedCensusFV2Principal.search
#print axioms ProjectedCensusFV2Principal.quantitative
#print axioms ProjectedCensusFV2Principal.enumeration
#print axioms ProjectedCensusFV2Principal.comparison
#print axioms ProjectedCensusFV2Principal.principal
#print axioms ProjectedCensusFV2Principal.selective
