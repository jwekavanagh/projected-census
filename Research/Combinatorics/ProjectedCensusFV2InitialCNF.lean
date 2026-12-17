module
public import Research.Combinatorics.ProjectedCensusFV2CertificateRow

@[expose] public section
namespace ProjectedCensusFV2InitialCNF
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}
open ProjectedCensusFV2Neighborhood
open ProjectedCensusFV8D (Lit Clause CNF clauseSat cnfSat cnf_append encodeCNF encodeLits encodeClauses)
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV2FactIndex (index complete alphabet cells cells_all)
open ProjectedCensusFV2TableauRules
open ProjectedCensusFV2TableauRun
open ProjectedCensusFV2CertificateRow

variable (q k : ℕ) (r : ℕ → Bool)

def initCNF (x : Word) (W T : ℕ) : CNF :=
  block x.length (fun j => force q k j x[j]?) ++
    block W (fun j => free q k (x.length+j)) ++
    block (T+1) (fun j => force q k (x.length+W+j) none)

theorem extractWord (x : Word) (W T : ℕ) (h : cnfSat r (initCNF q k x W T)) :
    ∃ y : Word, y.length ≤ W ∧ ∀ j ≤ T, atCell q k r j (x ++ y)[j]? := by
  simp only [initCNF,cnf_append,block_iff,force_iff] at h
  obtain ⟨⟨pre,h⟩,post⟩ := h
  obtain ⟨y,le,hy⟩ := extract q k r _ _ h
  refine ⟨y,le,fun j hj => ?_⟩
  by_cases p : j < x.length
  · rw [List.getElem?_append_left p]
    exact pre _ p
  rw [List.getElem?_append_right (by omega)]
  by_cases b : j-x.length < W
  · simpa only [Nat.add_sub_of_le (show x.length ≤ j by omega)] using hy _ b
  rw [List.getElem?_eq_none (by omega)]
  simpa only [Nat.add_sub_of_le (show x.length+W ≤ j by omega)] using
    post (j-(x.length+W)) (by omega)

theorem realizeWord (x y : Word) (W T : ℕ) (le : y.length ≤ W)
    (h : ∀ j c, atCell q k r j c ↔ (x ++ y)[j]? = c) :
    cnfSat r (initCNF q k x W T) := by
  simp only [initCNF,cnf_append,block_iff,force_iff,free_iff,h]
  refine ⟨⟨fun j hj => List.getElem?_append_left hj,fun j _ => ⟨⟨_,rfl⟩,?_⟩⟩,?_⟩
  · simp only [List.getElem?_eq_none_iff]
    omega
  · intro j _
    exact List.getElem?_eq_none (by rw [List.length_append]; omega)

def formula (M : Table q k) (x : Word) (W T : ℕ) := initCNF q k x W T ++ body M T

theorem correspondence (M : Table q k) (x : Word) (W T : ℕ) :
    (∃ v, cnfSat v (formula q k M x W T)) ↔
      ∃ y : Word, y.length ≤ W ∧ result M T (x ++ y) = [true] := by
  simp only [formula,cnf_append]
  constructor
  · rintro ⟨v,h,hb⟩
    obtain ⟨y,le,e⟩ := extractWord q k v _ _ _ h
    refine ⟨y,le,sound v M _ _ hb (fun j hj => ?_)⟩
    rw [trace,run,observe_start]
    exact e _ hj
  · rintro ⟨y,le,e⟩
    obtain ⟨v,h⟩ := actual M (x ++ y)
    refine ⟨v,realizeWord q k v x y W T le ?_,realize v M _ _ h e⟩
    intro j c
    rw [atCell,h,trace,run,observe_start]
    exact ⟨fun eq => ProjectedCensusFV2CertificateRow.unique eq,fun eq => by rw [eq]⟩

end ProjectedCensusFV2InitialCNF

#print axioms ProjectedCensusFV2InitialCNF.initCNF
#print axioms ProjectedCensusFV2InitialCNF.extractWord
#print axioms ProjectedCensusFV2InitialCNF.realizeWord
#print axioms ProjectedCensusFV2InitialCNF.formula
#print axioms ProjectedCensusFV2InitialCNF.correspondence
