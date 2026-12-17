module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.List.Nodup

@[expose] public section
namespace ProjectedCensusFV2Kernel

variable {I F : Type} [DecidableEq I] [Field F] [DecidableEq F]

def basis (i : I) : I → F := fun k => if i = k then 1 else 0

def eliminate (r : (I → F) → F) (b : I → I → F) (i : I) : I → I → F :=
  fun j k => b j k - r (b j) / r (b i) * b i k

def solve : List ((I → F) → F) → List I → (I → I → F) → (I → F)
  | [], [], _ => fun _ => 0
  | [], i :: _, b => b i
  | r :: rs, js, b =>
    match js.find? (fun i => decide (r (b i) ≠ 0)) with
    | none => solve rs js b
    | some i => solve rs (js.erase i) (eliminate r b i)

def LinearRow (r : (I → F) → F) : Prop :=
  ∀ x y : I → F, ∀ c : F, r (fun k => x k - c * y k) = r x - c * r y

theorem solve_spec (rs : List ((I → F) → F)) (js : List I) (b : I → I → F)
    (linear : ∀ r ∈ rs, LinearRow r)
    (nd : js.Nodup) (room : rs.length < js.length)
    (diag : ∀ j ∈ js, ∀ k ∈ js, b j k = basis j k) :
    solve rs js b ≠ 0 ∧ (∀ r ∈ rs, r (solve rs js b) = 0) ∧
      ∀ r, LinearRow r → (∀ j ∈ js, r (b j) = 0) → r (solve rs js b) = 0 := by
  induction rs generalizing js b with
  | nil =>
    cases js with
    | nil => simp at room
    | cons j js =>
      have hj := List.mem_cons_self (a := j) (l := js)
      refine ⟨?_, by simp, fun _ _ h => h j hj⟩
      intro eq
      have h := diag j hj j hj
      change b j = 0 at eq
      simp [eq, basis] at h
  | cons r rs ih =>
    have lr := linear r (by simp)
    have rest : ∀ t ∈ rs, LinearRow t := fun t ht => linear t (by simp [ht])
    rw [List.length_cons] at room
    rw [solve]
    split
    next h =>
      obtain ⟨nz,kill,keep⟩ := ih js b rest nd (by omega) diag
      refine ⟨nz, ?_, keep⟩
      rw [List.forall_mem_cons]
      refine ⟨keep r lr ?_, kill⟩
      simpa using List.find?_eq_none.mp h
    next i h =>
      have hi := List.mem_of_find?_eq_some h
      have nzr : r (b i) ≠ 0 := by simpa using List.find?_some h
      have sub : ∀ j ∈ js.erase i, j ∈ js := fun _ hj => List.mem_of_mem_erase hj
      have hd : ∀ j ∈ js.erase i, ∀ k ∈ js.erase i, eliminate r b i j k = basis j k := by
        intro j hj k hk
        have ne : i ≠ k := by
          intro e
          subst k
          exact nd.not_mem_erase hk
        simp [eliminate, diag j (sub j hj) k (sub k hk), diag i hi k (sub k hk), basis, ne]
      obtain ⟨nz,kill,keep⟩ := ih (js.erase i) (eliminate r b i) rest (nd.erase i)
        (by rw [List.length_erase_of_mem hi]; omega) hd
      refine ⟨nz, ?_, ?_⟩
      · rw [List.forall_mem_cons]
        refine ⟨keep r lr ?_, kill⟩
        intro j _
        unfold eliminate
        rw [lr, div_mul_cancel₀ _ nzr, sub_self]
      · intro t lt ht
        apply keep t lt
        intro j hj
        unfold eliminate
        rw [lt, ht j (sub j hj), ht i hi, mul_zero, sub_zero]

theorem kernel (rs : List ((I → F) → F)) (js : List I)
    (linear : ∀ r ∈ rs, LinearRow r)
    (nd : js.Nodup) (room : rs.length < js.length) :
    solve rs js basis ≠ 0 ∧ ∀ r ∈ rs, r (solve rs js basis) = 0 := by
  have h := solve_spec rs js basis linear nd room (by intros; rfl)
  exact ⟨h.1,h.2.1⟩

variable {m : Nat}

def table (e : Fin m ≃ I) (b : I → I → F) : I → I → F :=
  let rows := Vector.ofFn fun i => Vector.ofFn fun j => b (e i) (e j)
  fun i j => rows[(e.symm i).val][(e.symm j).val]

omit [DecidableEq I] [Field F] [DecidableEq F] in
theorem table_eq (e : Fin m ≃ I) (b : I → I → F) : table e b = b := by
  funext i j
  simp [table]

def run (e : Fin m ≃ I) : List ((I → F) → F) → List I → (I → I → F) → (I → F)
  | [], [], _ => fun _ => 0
  | [], i :: _, b => b i
  | r :: rs, js, b =>
    match js.find? (fun i => decide (r (b i) ≠ 0)) with
    | none => run e rs js b
    | some i => run e rs (js.erase i) (table e (eliminate r b i))

theorem run_eq (e : Fin m ≃ I) (rs : List ((I → F) → F)) (js : List I) (b : I → I → F) :
    run e rs js b = solve rs js b := by
  induction rs generalizing js b with
  | nil => cases js <;> rfl
  | cons r rs ih =>
    rw [run, solve]
    split <;> simp only [ih, table_eq]

def solution (e : Fin m ≃ I) (rs : List ((I → F) → F)) : I → F :=
  run e rs (List.ofFn e) basis

theorem solution_spec (e : Fin m ≃ I) (rs : List ((I → F) → F))
    (linear : ∀ r ∈ rs, LinearRow r) (room : rs.length < m) :
    solution e rs ≠ 0 ∧ ∀ r ∈ rs, r (solution e rs) = 0 := by
  unfold solution
  rw [run_eq]
  exact kernel rs _ linear (List.nodup_ofFn.mpr e.injective) (by simpa using room)

end ProjectedCensusFV2Kernel

#print axioms ProjectedCensusFV2Kernel.basis
#print axioms ProjectedCensusFV2Kernel.eliminate
#print axioms ProjectedCensusFV2Kernel.solve
#print axioms ProjectedCensusFV2Kernel.LinearRow
#print axioms ProjectedCensusFV2Kernel.solve_spec
#print axioms ProjectedCensusFV2Kernel.kernel
#print axioms ProjectedCensusFV2Kernel.table
#print axioms ProjectedCensusFV2Kernel.table_eq
#print axioms ProjectedCensusFV2Kernel.run
#print axioms ProjectedCensusFV2Kernel.run_eq
#print axioms ProjectedCensusFV2Kernel.solution
#print axioms ProjectedCensusFV2Kernel.solution_spec
