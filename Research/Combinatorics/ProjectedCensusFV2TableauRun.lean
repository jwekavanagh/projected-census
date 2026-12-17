module
public import Research.Combinatorics.ProjectedCensusFV2TableauRules

@[expose] public section
namespace ProjectedCensusFV2TableauRun
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}
open ProjectedCensusFV2Neighborhood
open ProjectedCensusFV8D (Lit Clause CNF clauseSat cnfSat cnf_append encodeCNF encodeLits encodeClauses)
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV2FactIndex (index complete alphabet cells cells_all)
open ProjectedCensusFV2TableauRules

def finish (T : ℕ) (a : Symbol q k) : CNF :=
  if a.2.1 = some true then [] else [[(index T 0 a,false)]]

variable (r : ℕ → Bool) (M : Table q k)

theorem finish_iff (T : ℕ) (a : Symbol q k) :
    cnfSat r (finish T a) ↔ (Has r T 0 a → a.2.1 = some true) := by
  unfold finish
  split <;> simp_all [cnfSat,clauseSat,Has]

def body (T : ℕ) := block T (layer M T) ++ every (finish (q := q) (k := k) T)

theorem body_iff (T : ℕ) : cnfSat r (body M T) ↔
    (∀ t < T, ∀ j < T+2, Step r M t j) ∧
    (∀ a : Symbol q k, Has r T 0 a → a.2.1 = some true) := by
  simp only [body,cnf_append,block_iff,layer_iff,every_iff,finish_iff]

def trace (x : Word) (t j : ℕ) := observe (run M t (start x)) j

theorem actual (x : Word) :
    ∃ v : ℕ → Bool, ∀ t j (a : Symbol q k), Has v t j a ↔ trace M x t j = a := by
  classical
  refine ⟨fun i => decide (∃ t j, index t j (trace M x t j) = i),fun t j a => ?_⟩
  simp only [Has,decide_eq_true_eq]
  constructor
  · rintro ⟨u,i,e⟩
    obtain ⟨rfl,rfl,h⟩ := ProjectedCensusFV2FactIndex.inj e
    exact h
  · rintro rfl; exact ⟨_,_,rfl⟩

theorem advance (x : Word) (t j : ℕ) :
    trace M x (t+1) j =
      localStep M (decide (j = 0)) (decide (j = 1)) (trace M x t 0)
        (trace M x t (j-1)) (trace M x t j) (trace M x t (j+1)) := by
  unfold trace
  rw [run_add,local_spec]

theorem sound (x : Word) (T : ℕ) (h : cnfSat r (body M T))
    (init : ∀ j ≤ T, Has r 0 j (trace M x 0 j)) : result M T x = [true] := by
  obtain ⟨step,last⟩ := (body_iff r M T).mp h
  have live (t j : ℕ) (hj : t+j ≤ T) : Has r t j (trace M x t j) := by
    induction t generalizing j with
    | zero => exact init j (by omega)
    | succ t ih =>
      rw [advance]
      exact step t (by omega) j (by omega) _ _ _ _
        (ih 0 (by omega)) (ih _ (by omega)) (ih _ (by omega)) (ih _ (by omega))
  exact (accept_mark _).mp (last _ (live T 0 le_rfl))

theorem realize (x : Word) (T : ℕ)
    (hr : ∀ t j (a : Symbol q k), Has r t j a ↔ trace M x t j = a)
    (ok : result M T x = [true]) : cnfSat r (body M T) := by
  rw [body_iff]
  constructor
  · intro t _ j _ u v w z
    simp only [hr]
    rintro rfl rfl rfl rfl
    exact advance M x t j
  · intro a ha
    rw [← (hr _ _ _).mp ha]
    exact (accept_mark _).mpr ok

end ProjectedCensusFV2TableauRun

#print axioms ProjectedCensusFV2TableauRun.finish
#print axioms ProjectedCensusFV2TableauRun.finish_iff
#print axioms ProjectedCensusFV2TableauRun.body
#print axioms ProjectedCensusFV2TableauRun.body_iff
#print axioms ProjectedCensusFV2TableauRun.trace
#print axioms ProjectedCensusFV2TableauRun.actual
#print axioms ProjectedCensusFV2TableauRun.advance
#print axioms ProjectedCensusFV2TableauRun.sound
#print axioms ProjectedCensusFV2TableauRun.realize
