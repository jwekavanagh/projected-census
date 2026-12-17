module
public import Research.Combinatorics.ProjectedCensusFV2RootTable

@[expose] public section
namespace ProjectedCensusFV2RootSearch
open Polynomial ProjectedCensusFV2Roots ProjectedCensusFV2RootTable

variable {F : Type} [Field F]

def digit (F : Type) [Field F] (u : Bool) : F := if u then 1 else 0

noncomputable def word (F : Type) [Field F] : List Bool → F[X]
  | [] => 0
  | u :: w => X * word F w + C (digit F u)

def test (k : ℕ) (A : Table F) (u : Bool) := translate k A (digit F u) 0 0

variable {k b : ℕ} {A : Table F} {P : Bi F}

theorem test_spec (h : Models k b A P) (u : Bool) :
    test k A u = (face P).eval (digit F u) := by
  rw [test,(translated h _).2.2]
  change constantCoeff _ = _
  rw [← coeff_map,map_taylor,taylor_coeff_zero]
  simp [face]

variable [DecidableEq F]

def leaf (b : ℕ) (A : Table F) : Bool :=
  (List.range (b+1)).all fun j => A 0 j == 0

theorem leaf_spec (h : Models k b A P) : leaf b A = true ↔ P.eval 0 = 0 := by
  rw [← coeff_zero_eq_eval_zero]
  simp only [leaf,List.all_eq_true,List.mem_range,beq_iff_eq,h.2.2]
  constructor
  · intro he
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro j
    rw [coeff_zero]
    by_cases hj : j < b+1
    · exact he j hj
    exact coeff_eq_zero_of_natDegree_lt ((h.2.1 0).trans_lt (by omega))
  · intro he j _
    rw [he,coeff_zero]

abbrev Result := List (List Bool) × ℕ

def branch (k b : ℕ) (A : Table F) (u : Bool) (next : Table F → Result) : Result :=
  if test k A u = 0 then
    let r := next (child k b A (digit F u))
    (r.1.map (u :: ·),r.2+1)
  else ([],0)

def run (k : ℕ) : ℕ → ℕ → Table F → Result
  | 0,b,A => (if leaf b A then [[]] else [],0)
  | d+1,b,A =>
    let left := branch k b A false (run k d (b+k))
    let right := branch k b A true (run k d (b+k))
    (left.1 ++ right.1,left.2+right.2)

def Spec (P : Bi F) (d : ℕ) (r : Result) : Prop :=
  (∀ w, w ∈ r.1 ↔ w.length = d ∧ P.eval (word F w) = 0) ∧
    r.2 ≤ d * (face P).natDegree

theorem branch_spec (h : Models k b A P) (hp : face P ≠ 0) (d : ℕ) (u : Bool)
    (next : Table F → Result)
    (ih : ∀ {Q : Bi F} {B}, Models k (b+k) B Q → face Q ≠ 0 → Spec Q d (next B)) :
    let r := branch k b A u next
    (∀ w, w ∈ r.1 ↔ ∃ v, w = u::v ∧ v.length = d ∧ P.eval (word F (u::v)) = 0) ∧
    r.2 ≤ (d+1) * (face P).rootMultiplicity (digit F u) := by
  simp only [branch,test_spec h]
  split
  next root =>
    obtain ⟨n,Q,e,hq,m⟩ := child_spec h hp (digit F u)
    obtain ⟨ok,bound⟩ := ih m hq
    obtain ⟨hn,deg⟩ := child_degree P hp _ n Q e
    constructor
    · intro w
      simp only [List.mem_map,ok,word,child_eval P _ n Q e]
      exact exists_congr fun v => ⟨fun a => ⟨a.2.symm,a.1⟩,fun a => ⟨a.2,a.1.symm⟩⟩
    · have pos : 0 < (face P).rootMultiplicity (digit F u) :=
        (rootMultiplicity_pos hp).mpr root
      rw [Nat.succ_mul]
      exact Nat.add_le_add (bound.trans (Nat.mul_le_mul_left _ (deg.trans hn))) pos
  next bad =>
    refine ⟨?_,Nat.zero_le _⟩
    intro w
    simp only [List.not_mem_nil,false_iff]
    rintro ⟨v,_,_,ev⟩
    exact bad (forced_digit P _ _ ev)

theorem run_spec (d : ℕ) (h : Models k b A P) (hp : face P ≠ 0) :
    Spec P d (run k d b A) := by
  induction d generalizing b A P with
  | zero =>
    refine ⟨?_,by simp [run]⟩
    intro w
    cases w <;> by_cases e : P.eval 0 = 0 <;> simp [run,leaf_spec h,word,e]
  | succ d ih =>
    obtain ⟨hl,cl⟩ := branch_spec h hp d false (run k d (b+k)) (fun m p => ih m p)
    obtain ⟨hr,cr⟩ := branch_spec h hp d true (run k d (b+k)) (fun m p => ih m p)
    rw [run]
    constructor
    · intro w
      simp only [List.mem_append,hl,hr]
      cases w with
      | nil => simp
      | cons u w => cases u <;> simp
    · apply (Nat.add_le_add cl cr).trans
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left _ (binary_budget _)

def extract (k b d : ℕ) (A : Table F) := run k d b (reduce k b A)

theorem extract_spec (d : ℕ) (h : Models k b A P) (hp : P ≠ 0) :
    (∀ w, w ∈ (extract k b d A).1 ↔ w.length = d ∧ P.eval (word F w) = 0) ∧
    (extract k b d A).2 ≤ d*k := by
  obtain ⟨n,Q,eq,hq⟩ := normalize P hp
  obtain ⟨ok,cost⟩ := run_spec d (reduced h eq hq).2 hq
  refine ⟨?_,cost.trans (Nat.mul_le_mul_left _ ((face_degree P Q n eq).trans h.1))⟩
  intro w
  rw [norm_eval P Q n eq]
  exact ok w

theorem run_width (d : ℕ) (h : Models k b A P) (hp : face P ≠ 0) :
    (run k d b A).1.length ≤ max 1 (face P).natDegree := by
  induction d generalizing b A P with
  | zero =>
    rw [run]
    split <;> simp
  | succ d ih =>
    have one (u : Bool) :
        (branch k b A u (run k d (b+k))).1.length ≤
          (face P).rootMultiplicity (digit F u) := by
      simp only [branch,test_spec h]
      split
      next root =>
        obtain ⟨n,Q,e,hq,m⟩ := child_spec h hp (digit F u)
        obtain ⟨hn,deg⟩ := child_degree P hp _ n Q e
        rw [List.length_map]
        exact (ih m hq).trans (max_le ((rootMultiplicity_pos hp).mpr root) (deg.trans hn))
      next => exact Nat.zero_le _
    rw [run]
    simp only [List.length_append]
    exact (Nat.add_le_add (one false) (one true)).trans ((binary_budget _).trans (le_max_right _ _))

theorem extract_width (d : ℕ) (h : Models k b A P) (hp : P ≠ 0) :
    (extract k b d A).1.length ≤ max 1 k := by
  obtain ⟨n,Q,eq,hq⟩ := normalize P hp
  exact (run_width d (reduced h eq hq).2 hq).trans
    (max_le_max le_rfl ((face_degree P Q n eq).trans h.1))

end ProjectedCensusFV2RootSearch

#print axioms ProjectedCensusFV2RootSearch.digit
#print axioms ProjectedCensusFV2RootSearch.word
#print axioms ProjectedCensusFV2RootSearch.test
#print axioms ProjectedCensusFV2RootSearch.test_spec
#print axioms ProjectedCensusFV2RootSearch.leaf
#print axioms ProjectedCensusFV2RootSearch.leaf_spec
#print axioms ProjectedCensusFV2RootSearch.branch
#print axioms ProjectedCensusFV2RootSearch.run
#print axioms ProjectedCensusFV2RootSearch.Spec
#print axioms ProjectedCensusFV2RootSearch.branch_spec
#print axioms ProjectedCensusFV2RootSearch.run_spec
#print axioms ProjectedCensusFV2RootSearch.extract
#print axioms ProjectedCensusFV2RootSearch.extract_spec
#print axioms ProjectedCensusFV2RootSearch.run_width
#print axioms ProjectedCensusFV2RootSearch.extract_width
