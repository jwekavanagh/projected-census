module
public import Research.Combinatorics.ProjectedCensusFV2Inverse

@[expose] public section
namespace ProjectedCensusFV2Matrix

open Research.ProjectedCensus.BinaryLinear ProjectedCensusFV2Gauss ProjectedCensusFV2Inverse

variable {n p : Nat}

theorem row_eval (f : Vec n → Bool)
    (add : ∀ x y, f (plus x y) = (f x != f y)) (x : Vec n) :
    form (fun i => f (identity n i)) x = f x := by
  let a : Vec n := fun i => f (identity n i)
  let g := fun z => form a z != f z
  have gadd : ∀ u v, g (plus u v) = (g u != g v) := by
    intro u v
    unfold g
    rw [form_add, add]
    cases form a u <;> cases form a v <;> cases f u <;> cases f v <;> rfl
  have zero : ∀ i : Fin n, 0 ≤ i.val → g (identity n i) = false := by
    intro i _
    have h : form a (identity n i) = a i := by
      unfold form
      rw [dot_symm]
      exact congrFun (matVec_identity a) i
    simp [g,h,a]
  have he := determined g gadd 0 zero x (plus x x) (by intro i hi; omega)
  rw [gadd] at he
  change form a x = f x
  unfold g at he
  simpa using he

def rows (f : Vec n → Vec p) (j : Nat) : Vec n :=
  if h : j < p then fun i => f (identity n i) ⟨j,h⟩ else fun _ => false

theorem rows_eval (f : Vec n → Vec p)
    (add : ∀ x y, f (plus x y) = plus (f x) (f y)) :
    rawMap (rows f) p = f := by
  funext x j
  simp only [rawMap, rows, j.isLt]
  exact row_eval (fun z => f z j) (fun u v => congrFun (add u v) j) x

variable {T : Type}

def compile (ts : List T) (f : (n : Nat) → T → Vec n → Vec p) : Raw :=
  fun n => ts.map fun t => rows (f n t)

theorem compile_length (ts : List T) (f : (n : Nat) → T → Vec n → Vec p) (n : Nat) :
    (compile ts f n).length = ts.length := by simp [compile]

theorem compile_spread (ts : List T) (full : ∀ t, t ∈ ts)
    (f : (n : Nat) → T → Vec n → Vec p)
    (add : ∀ n t x y, f n t (plus x y) = plus (f n t x) (f n t y))
    (m B D : Nat)
    (spread : ∀ n ≤ m, p < n → ∀ S : Finset (Vec n), B ≤ S.card →
      ∃ t, D ≤ (S.image (f n t)).card) :
    Spread (compile ts f) m p B D := by
  intro n hn hp S big
  obtain ⟨t,h⟩ := spread n hn hp S big
  refine ⟨rows (f n t), List.mem_map.mpr ⟨t,full t,rfl⟩, ?_⟩
  rwa [rows_eval _ (add n t)]

theorem compile_labels {Y : Type} [Add Y] [DecidableEq Y]
    (ts : List T) (full : ∀ t, t ∈ ts) (enc : Y → Vec p) (inj : Function.Injective enc)
    (enc_add : ∀ x y, enc (x + y) = plus (enc x) (enc y))
    (f : (n : Nat) → T → Vec n → Y)
    (add : ∀ n t x y, f n t (plus x y) = f n t x + f n t y)
    (m B D : Nat)
    (spread : ∀ n ≤ m, p < n → ∀ S : Finset (Vec n), B ≤ S.card →
      ∃ t, D ≤ (S.image (f n t)).card) :
    Spread (compile ts (fun n t x => enc (f n t x))) m p B D := by
  apply compile_spread ts full
  · intro n t x y
    rw [add, enc_add]
  · intro n hn h S big
    obtain ⟨t,ht⟩ := spread n hn h S big
    refine ⟨t,?_⟩
    have eq := Finset.card_image_of_injective (S.image (f n t)) inj
    rw [Finset.image_image] at eq
    exact ht.trans_eq eq.symm

end ProjectedCensusFV2Matrix

#print axioms ProjectedCensusFV2Matrix.row_eval
#print axioms ProjectedCensusFV2Matrix.rows
#print axioms ProjectedCensusFV2Matrix.rows_eval
#print axioms ProjectedCensusFV2Matrix.compile
#print axioms ProjectedCensusFV2Matrix.compile_length
#print axioms ProjectedCensusFV2Matrix.compile_spread
#print axioms ProjectedCensusFV2Matrix.compile_labels
