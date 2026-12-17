module
public import Research.Combinatorics.ProjectedCensusFV2InitialCNF

@[expose] public section
namespace ProjectedCensusFV2CanonicalCNF
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}
open ProjectedCensusFV2Neighborhood
open ProjectedCensusFV8D (Lit Clause CNF clauseSat cnfSat cnf_append encodeCNF encodeLits encodeClauses)
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV2FactIndex (index complete alphabet cells cells_all)
open ProjectedCensusFV2TableauRules
open ProjectedCensusFV2TableauRun
open ProjectedCensusFV2CertificateRow

open ProjectedCensusFV2Masks (indexed SAT formula_roundtrip)
open ProjectedCensusFV2InitialCNF (formula correspondence)

def serialize (F : CNF) := encodeCNF (encodeClauses F).length F

theorem literal (c : Clause) (l : Lit) (h : l ∈ c) : l.1 < (encodeLits c).length := by
  induction c with
  | nil => simp at h
  | cons a c ih =>
    simp only [encodeLits,List.length_append,encodeNat,List.length_replicate,List.length_singleton]
    rcases List.mem_cons.mp h with rfl|h
    · omega
    · have := ih h
      omega

theorem valid (F : CNF) : indexed (encodeClauses F).length F := by
  intro c hc l hl
  induction F with
  | nil => simp at hc
  | cons a F ih =>
    rw [encodeClauses,List.length_append,List.length_append]
    rcases List.mem_cons.mp hc with rfl|h
    · have := literal c l hl
      omega
    · have := ih h
      omega

theorem spec (F : CNF) : SAT (serialize F) ↔ ∃ v, cnfSat v F := by
  constructor
  · rintro ⟨n,f,e,_,_,sat⟩
    rw [serialize,formula_roundtrip] at e
    cases e
    exact sat
  · exact fun h => ⟨_,F,formula_roundtrip _ _,rfl,valid F,h⟩

def instanceOf (M : Table q k) (x : Word) (W T : ℕ) := serialize (formula q k M x W T)

theorem accepts (M : Table q k) (x : Word) (W T : ℕ) :
    SAT (instanceOf M x W T) ↔ ∃ y : Word, y.length ≤ W ∧ result M T (x ++ y) = [true] :=
  (spec _).trans (correspondence q k M x W T)

end ProjectedCensusFV2CanonicalCNF

#print axioms ProjectedCensusFV2CanonicalCNF.serialize
#print axioms ProjectedCensusFV2CanonicalCNF.literal
#print axioms ProjectedCensusFV2CanonicalCNF.valid
#print axioms ProjectedCensusFV2CanonicalCNF.spec
#print axioms ProjectedCensusFV2CanonicalCNF.instanceOf
#print axioms ProjectedCensusFV2CanonicalCNF.accepts
