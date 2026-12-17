module
public import Research.Combinatorics.ProjectedCensusFV2TableauRun

@[expose] public section
namespace ProjectedCensusFV2CertificateRow
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}
open ProjectedCensusFV2Neighborhood
open ProjectedCensusFV8D (Lit Clause CNF clauseSat cnfSat cnf_append encodeCNF encodeLits encodeClauses)
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV2FactIndex (index complete alphabet cells cells_all)
open ProjectedCensusFV2TableauRules

def initial (q k : ℕ) (c : Cell) : Symbol q k :=
  (0,none,fun i => if i = 0 then c else none)

theorem observe_start (x : Word) (j : ℕ) :
    observe (start (q := q) (k := k) x) j = initial q k x[j]? := by
  unfold observe start initial
  congr 2
  funext i
  by_cases h : i = 0 <;> simp [h]

theorem unique {a b : Cell} (h : initial q k a = initial q k b) : a = b := by
  simpa [initial] using congrArg (fun z : Symbol q k => z.2.2 0) h

variable (q k : ℕ) (r : ℕ → Bool)

def atCell (j : ℕ) (c : Cell) := Has r 0 j (initial q k c)
def addr (j : ℕ) (c : Cell) := index 0 j (initial q k c)
def force (j : ℕ) (c : Cell) : CNF := [[(addr q k j c,true)]]
def free (j : ℕ) : CNF :=
  [[(addr q k j none,true),(addr q k j (some false),true),(addr q k j (some true),true)],
    [(addr q k j none,false),(addr q k (j+1) none,true)]]

theorem force_iff (j : ℕ) (c : Cell) : cnfSat r (force q k j c) ↔ atCell q k r j c := by
  simp [force,cnfSat,clauseSat,addr,atCell,Has]

theorem free_iff (j : ℕ) : cnfSat r (free q k j) ↔
    (∃ c, atCell q k r j c) ∧ (atCell q k r j none → atCell q k r (j+1) none) := by
  have e : (∃ c, atCell q k r j c) ↔ atCell q k r j none ∨
      atCell q k r j (some false) ∨ atCell q k r j (some true) := by
    constructor
    · rintro ⟨c,h⟩
      match c with
      | none | some false | some true => simp [h]
    · rintro (h|h|h) <;> exact ⟨_,h⟩
  rw [e]
  simp [free,cnfSat,clauseSat,addr,atCell,Has,imp_iff_not_or]

theorem extract (m W : ℕ) (h : ∀ j < W, cnfSat r (free q k (m+j))) :
    ∃ y : Word, y.length ≤ W ∧ ∀ j < W, atCell q k r (m+j) y[j]? := by
  induction W generalizing m with
  | zero => exact ⟨[],le_rfl,by simp⟩
  | succ W ih =>
    obtain ⟨c,hc⟩ := ((free_iff q k r m).mp (h 0 (by omega))).1
    cases c with
    | none =>
      refine ⟨[],Nat.zero_le _,fun j hj => ?_⟩
      rw [List.getElem?_nil]
      induction j with
      | zero => exact hc
      | succ j step =>
        rw [← Nat.add_assoc]
        exact ((free_iff _ _ _ _).mp (h j (by omega))).2 (step (by omega))
    | some b =>
      obtain ⟨z,hz,hv⟩ := ih (m+1) (by
        intro j hj
        rw [show m+1+j = m+(j+1) by omega]
        exact h _ (by omega))
      refine ⟨b::z,Nat.succ_le_succ hz,fun j hj => ?_⟩
      cases j with
      | zero => exact hc
      | succ j =>
        rw [show m+(j+1) = m+1+j by omega]
        exact hv j (by omega)

end ProjectedCensusFV2CertificateRow

#print axioms ProjectedCensusFV2CertificateRow.initial
#print axioms ProjectedCensusFV2CertificateRow.observe_start
#print axioms ProjectedCensusFV2CertificateRow.unique
#print axioms ProjectedCensusFV2CertificateRow.atCell
#print axioms ProjectedCensusFV2CertificateRow.addr
#print axioms ProjectedCensusFV2CertificateRow.force
#print axioms ProjectedCensusFV2CertificateRow.free
#print axioms ProjectedCensusFV2CertificateRow.force_iff
#print axioms ProjectedCensusFV2CertificateRow.free_iff
#print axioms ProjectedCensusFV2CertificateRow.extract
