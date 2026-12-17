module
public import Research.Combinatorics.ProjectedCensusFV2Bridge
public import Research.Combinatorics.ProjectedCensusFV2Selector

@[expose] public section
namespace ProjectedCensusFV2Transfer
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2Selector
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Uniform

variable {A : Type} [LinearOrder A]

def comparator (r : Reduction (List Bool) A) (sel : A → A → A) (b : ℕ) : Comparator :=
  fun xs i => (ProjectedCensusFV2Selector.extend r sel xs (schedule (maxLen xs) b))[i.val]'(
    by rw [total_width]; exact i.isLt)

theorem maxBound (xs : Inputs) (x : List Bool) (hx : x ∈ xs) : x.length ≤ maxLen xs := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [maxLen]
    rcases List.mem_cons.mp hx with rfl|h
    · exact le_max_left _ _
    · exact le_max_of_le_right (ih h)

theorem exclusion (r : Reduction (List Bool) A) (sel : A → A → A) (b : ℕ)
    (P : A → Prop) [DecidablePred P] (good : Selects P sel)
    (correct : ∀ x, evaluate r (fun y => decide (P y)) x = true ↔ SAT x)
    (cost : ∀ x, (r.queries x).length ≤ (x.length+2)^b) :
    Threshold (fun H => schedule H b) (fun i v => v i) (answer (comparator r sel b)) := by
  intro xs promise agree
  let truth := evaluate r (fun y => decide (P y))
  have h := all_lengths r sel xs P good truth (fun _ => rfl) (maxLen xs) b
    (fun x hx => (cost x).trans (Nat.pow_le_pow_left (Nat.add_le_add_right (maxBound xs x hx) 2) b))
    promise
  apply h.2
  apply List.ext_getElem (by rw [h.1,List.length_map])
  intro i hi _
  have lt : i < xs.length := hi.trans_eq h.1
  have eq := agree i lt
  simp only [answer,lt,↓reduceDIte,comparator] at eq
  rw [List.getElem_map]
  exact Bool.eq_iff_iff.mpr (eq.trans (correct _).symm)

def enumerator (r : Reduction (List Bool) A) (sel : A → A → A) (b : ℕ) : CircuitList :=
  decoder (ProjectedCensusFV2Bridge.arity ((b+3)*(b+2)) 1)
    (fun _ => answer (comparator r sel b))

theorem reconstruction (r : Reduction (List Bool) A) (sel : A → A → A) (b : ℕ)
    (P : A → Prop) [DecidablePred P] (good : Selects P sel)
    (correct : ∀ x, evaluate r (fun y => decide (P y)) x = true ↔ SAT x)
    (cost : ∀ x, (r.queries x).length ≤ (x.length+2)^b) :
    Covers (enumerator r sel b) ∧
    ∀ x, (∀ w, search (enumerator r sel b) x = some w → ValidWitness x w ∧ w.length ≤ x.length) ∧
      (search (enumerator r sel b) x = none ↔ ¬ SAT x) := by
  apply ProjectedCensusFV2Bridge.threshold (comparator r sel b) (fun H => schedule H b)
    ((b+3)*(b+2)) 1 _ (exclusion r sel b P good correct cost)
  intro n
  rw [pow_one,Nat.mul_comm]
  exact logarithmic n b

end ProjectedCensusFV2Transfer

#print axioms ProjectedCensusFV2Transfer.comparator
#print axioms ProjectedCensusFV2Transfer.maxBound
#print axioms ProjectedCensusFV2Transfer.exclusion
#print axioms ProjectedCensusFV2Transfer.enumerator
#print axioms ProjectedCensusFV2Transfer.reconstruction
