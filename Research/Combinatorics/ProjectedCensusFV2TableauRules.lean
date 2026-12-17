module
public import Research.Combinatorics.ProjectedCensusFV2FactIndex

@[expose] public section
namespace ProjectedCensusFV2TableauRules
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}
open ProjectedCensusFV2Neighborhood
open ProjectedCensusFV8D (Lit Clause CNF clauseSat cnfSat cnf_append encodeCNF encodeLits encodeClauses)
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV2FactIndex (index complete alphabet cells cells_all)

variable (r : ℕ → Bool)

theorem all {α : Type} (xs : List α) (f : α → CNF) :
    cnfSat r (xs.flatMap f) ↔ ∀ x ∈ xs, cnfSat r (f x) := by
  induction xs with
  | nil => simp [cnfSat]
  | cons a xs ih => simp [cnf_append,ih]

def every (f : Symbol q k → CNF) := (alphabet q k).flatMap f

theorem every_iff (f : Symbol q k → CNF) :
    cnfSat r (every f) ↔ ∀ a, cnfSat r (f a) := by
  simp only [every,all,complete,forall_true_left]

def block (n : ℕ) (f : ℕ → CNF) := (List.range n).flatMap f

theorem block_iff (n : ℕ) (f : ℕ → CNF) :
    cnfSat r (block n f) ↔ ∀ j < n, cnfSat r (f j) := by
  simp only [block,all,List.mem_range]

def Has (t j : ℕ) (a : Symbol q k) := r (index t j a) = true

variable (M : Table q k)

def rule (t j : ℕ) (a b : Bool) (u v w z : Symbol q k) : CNF :=
  [[(index t 0 u,false),(index t (j-1) v,false),(index t j w,false),(index t (j+1) z,false),
    (index (t+1) j (localStep M a b u v w z),true)]]

theorem rule_iff (t j : ℕ) (a b : Bool) (u v w z : Symbol q k) :
    cnfSat r (rule M t j a b u v w z) ↔
      (Has r t 0 u → Has r t (j-1) v → Has r t j w → Has r t (j+1) z →
        Has r (t+1) j (localStep M a b u v w z)) := by
  simp [rule,cnfSat,clauseSat,Has,imp_iff_not_or]

def group (t j : ℕ) (a b : Bool) : CNF :=
  every fun u => every fun v => every fun w => every fun z => rule M t j a b u v w z

def layer (D t : ℕ) :=
  group M t 0 true false ++ group M t 1 false true ++
    block D (fun j => group M t (j+2) false false)

def Step (t j : ℕ) :=
  ∀ u v w z, Has r t 0 u → Has r t (j-1) v → Has r t j w → Has r t (j+1) z →
    Has r (t+1) j (localStep M (decide (j = 0)) (decide (j = 1)) u v w z)

theorem layer_iff (D t : ℕ) :
    cnfSat r (layer M D t) ↔ ∀ j < D+2, Step r M t j := by
  simp only [layer,cnf_append,block_iff,group,every_iff,rule_iff]
  constructor
  · rintro ⟨⟨a,b⟩,c⟩ j hj
    match j with
    | 0 => exact a
    | 1 => exact b
    | n+2 => exact c n (by omega)
  · intro h
    exact ⟨⟨h 0 (by omega),h 1 (by omega)⟩,fun j hj => h (j+2) (by omega)⟩

end ProjectedCensusFV2TableauRules

#print axioms ProjectedCensusFV2TableauRules.all
#print axioms ProjectedCensusFV2TableauRules.every
#print axioms ProjectedCensusFV2TableauRules.every_iff
#print axioms ProjectedCensusFV2TableauRules.block
#print axioms ProjectedCensusFV2TableauRules.block_iff
#print axioms ProjectedCensusFV2TableauRules.Has
#print axioms ProjectedCensusFV2TableauRules.rule
#print axioms ProjectedCensusFV2TableauRules.rule_iff
#print axioms ProjectedCensusFV2TableauRules.group
#print axioms ProjectedCensusFV2TableauRules.layer
#print axioms ProjectedCensusFV2TableauRules.Step
#print axioms ProjectedCensusFV2TableauRules.layer_iff
