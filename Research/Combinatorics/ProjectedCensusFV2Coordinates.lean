module
public import Research.Combinatorics.ProjectedCensusFV2Projection
public import Research.Combinatorics.ProjectedCensusFV2Word
public import Mathlib.Data.Fin.Tuple.Basic
public import Research.Combinatorics.ProjectedCensusFV2Enumeration
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace ProjectedCensusFV2Coordinates

open ProjectedCensusFV2Projection ProjectedCensusFV2RecursiveField ProjectedCensusFV2Word

def join (m : Nat) : Coordinates m × Coordinates m ≃ Coordinates (m + m) where
  toFun x := Fin.append x.1 x.2
  invFun f := (fun i => f (Fin.castAdd m i), fun i => f (Fin.natAdd m i))
  left_inv _ := Prod.ext (funext (Fin.append_left _ _)) (funext (Fin.append_right _ _))
  right_inv _ := Fin.append_castAdd_natAdd

def flatten : (n : Nat) → Word n ≃ Coordinates (width n)
  | 0 => {
      toFun := fun x _ => x
      invFun := fun f => f ⟨0, by decide⟩
      left_inv := fun _ => rfl
      right_inv := by
        intro f
        change (fun _ : Fin 1 => f (0 : Fin 1)) = f
        exact funext fun i => congrArg f (Subsingleton.elim (0 : Fin 1) i) }
  | n + 1 => ((flatten n).prodCongr (flatten n)).trans (join (width n))

theorem flatten_add (n : Nat) (x y : Word n) :
    flatten n (wordAdd n x y) = flatten n x + flatten n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fin.append (flatten n (wordAdd n x.1 y.1)) (flatten n (wordAdd n x.2 y.2)) =
      Fin.append (flatten n x.1) (flatten n x.2) + Fin.append (flatten n y.1) (flatten n y.2)
    rw [ih, ih]
    funext i
    cases i using Fin.addCases <;> simp only [Pi.add_apply, Fin.append_left, Fin.append_right]

def indexed (n : Nat) :
    letI := (tower n).field
    (tower n).Carrier ≃+ Coordinates (width n) :=
  letI := (tower n).field
  { (wordEquiv n).trans (flatten n) with
    map_add' := by
      intro x y
      change flatten n (encode n (fieldAdd n x y)) = _
      rw [encode_add, flatten_add]
      rfl }

def project (n k : Nat) (h : k ≤ width n) :
    letI := (tower n).field
    (tower n).Carrier →+ Coordinates k :=
  letI := (tower n).field
  coordinateProjection (indexed n) h

theorem project_surjective (n k : Nat) (h : k ≤ width n) :
    letI := (tower n).field
    Function.Surjective (project n k h) := by
  let _ := (tower n).field
  exact coordinateProjection_surjective (indexed n) h

open ProjectedCensusFV2Enumeration ProjectedCensusFV2Hash

def listIndex {A : Type} [DecidableEq A] (xs : List A)
    (unique : xs.Nodup) (full : ∀ x, x ∈ xs) : Fin xs.length ≃ A where
  toFun := xs.get
  invFun x := ⟨xs.idxOf x, List.idxOf_lt_length_of_mem (full x)⟩
  left_inv i := Fin.ext (List.get_idxOf unique i)
  right_inv _ := List.idxOf_get _

def fieldEq (n : Nat) : DecidableEq (tower n).Carrier :=
  letI := (tower n).field
  fun x y => decidable_of_iff (indexed n x = indexed n y) (indexed n).injective.eq_iff

def enumerate (n : Nat) : Fin (2^(2^n)) ≃ (tower n).Carrier :=
  letI := fieldEq n
  (finCongr (enumerateLevel_exact_length n).symm).trans
    (listIndex (enumerateLevel n) (enumerateLevel_nodup n) (enumerateLevel_complete n))

theorem prefix_bound (n k j : Nat) (hk : 1 ≤ k)
    (size : 4*(j+1)*(2^k)^2 ≤ 2^(2^n))
    (ans : Nat → (tower n).Carrier × (tower n).Carrier → Coordinates k) :
    letI := (tower n).field
    ∃ h : k ≤ width n,
      (ProjectedCensusFV2E.decode (replies (enumerate n) (project n k h) ans)
        (j+1)).card < 2*(2^k)^2 := by
  let _ := (tower n).field
  let _ := (tower n).finite
  let _ := fieldEq n
  have h : k ≤ width n := by
    rw [width_exact]
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact le_trans (by
      have : 0 < 2^k := Nat.two_pow_pos k
      nlinarith [Nat.mul_le_mul_right ((2^k)^2) (show 1 ≤ 4*(j+1) by omega)]) size
  refine ⟨h, ?_⟩
  have big : 2 ≤ 2^k := Nat.le_self_pow (by omega) 2
  simpa only [coordinate_card, project] using coordinate_survivor_bound (indexed n) h (enumerate n)
    ans j (by rwa [coordinate_card]) (by rwa [coordinate_card])

end ProjectedCensusFV2Coordinates

#print axioms ProjectedCensusFV2Coordinates.join
#print axioms ProjectedCensusFV2Coordinates.flatten
#print axioms ProjectedCensusFV2Coordinates.flatten_add
#print axioms ProjectedCensusFV2Coordinates.indexed
#print axioms ProjectedCensusFV2Coordinates.project
#print axioms ProjectedCensusFV2Coordinates.project_surjective
#print axioms ProjectedCensusFV2Coordinates.listIndex
#print axioms ProjectedCensusFV2Coordinates.fieldEq
#print axioms ProjectedCensusFV2Coordinates.enumerate
#print axioms ProjectedCensusFV2Coordinates.prefix_bound
