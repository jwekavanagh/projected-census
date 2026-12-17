module
public import Research.Combinatorics.ProjectedCensusFV2Hash
public import Mathlib.Data.ZMod.Basic

/-!
Concrete coordinate truncation for projected census.

The field-coordinate equivalence remains an explicit input.
This module removes the independent surjectivity assumption
on the coordinate projection, not the field-construction
or uniform bit-time obligations.
-/

@[expose] public section

namespace ProjectedCensusFV2Projection

open ProjectedCensusFV2Hash

abbrev Coordinates (n : Nat) := Fin n → ZMod 2

def truncate {n k : Nat} (h : k ≤ n)
    (x : Coordinates n) : Coordinates k :=
  fun i => x ⟨i.val, lt_of_lt_of_le i.isLt h⟩

def extend {n k : Nat}
    (x : Coordinates k) : Coordinates n :=
  fun i =>
    if h : i.val < k then x ⟨i.val,h⟩ else 0

theorem truncate_extend {n k : Nat}
    (h : k ≤ n) (x : Coordinates k) :
    truncate h (extend (n := n) x) = x := by
  funext i
  simp [truncate, extend, i.isLt]

theorem truncate_surjective {n k : Nat}
    (h : k ≤ n) :
    Function.Surjective
      (truncate h : Coordinates n → Coordinates k) := by
  intro x
  exact ⟨extend x, truncate_extend h x⟩

def truncateHom {n k : Nat} (h : k ≤ n) :
    Coordinates n →+ Coordinates k where
  toFun := truncate h
  map_zero' := by
    rfl
  map_add' := by
    intro x y
    rfl

theorem truncateHom_surjective {n k : Nat}
    (h : k ≤ n) :
    Function.Surjective (truncateHom h) :=
  truncate_surjective h

variable {F : Type} [Field F]

def coordinateProjection {n k : Nat}
    (e : F ≃+ Coordinates n) (h : k ≤ n) :
    F →+ Coordinates k :=
  (truncateHom h).comp e.toAddMonoidHom

theorem coordinateProjection_surjective {n k : Nat}
    (e : F ≃+ Coordinates n) (h : k ≤ n) :
    Function.Surjective (coordinateProjection e h) := by
  intro z
  obtain ⟨v,hv⟩ := truncateHom_surjective h z
  obtain ⟨x,hx⟩ := e.surjective v
  refine ⟨x,?_⟩
  change truncateHom h (e x) = z
  rw [hx]
  exact hv

theorem coordinate_card (k : Nat) :
    Fintype.card (Coordinates k) = 2^k := by
  simp [Coordinates, Fintype.card_fun, ZMod.card]

variable [Fintype F] [DecidableEq F]

theorem coordinate_spread
    {X : Type} {n k d : Nat}
    (e : F ≃+ Coordinates n)
    (h : k ≤ n)
    (hk : 2 ≤ Fintype.card (Coordinates k))
    (size : 4*d*(Fintype.card (Coordinates k))^2
      ≤ Fintype.card F)
    (T : Finset X)
    (encode : X → Fin d → F)
    (inj : Set.InjOn encode T)
    (large : 2*(Fintype.card (Coordinates k))^2
      ≤ T.card) :
    ∃ i : F × F, ∀ z : Coordinates k,
      ∃ x ∈ T,
        hashMap (coordinateProjection e h) i (encode x) = z := by
  exact spread
    (coordinateProjection e h)
    (coordinateProjection_surjective e h)
    size hk T encode inj large

theorem coordinate_survivor_bound
    {n k q : Nat}
    (e : F ≃+ Coordinates n)
    (h : k ≤ n)
    (enumeration : Fin q ≃ F)
    (ans : Nat → F × F → Coordinates k)
    (j : Nat)
    (size : 4*(j+1)*(Fintype.card (Coordinates k))^2 ≤ q)
    (hk : 2 ≤ Fintype.card (Coordinates k)) :
    (ProjectedCensusFV2E.decode
      (replies enumeration (coordinateProjection e h) ans)
      (j+1)).card <
        2*(Fintype.card (Coordinates k))^2 := by
  exact survivor_bound enumeration
    (coordinateProjection e h)
    (coordinateProjection_surjective e h)
    ans j size hk

end ProjectedCensusFV2Projection

#print axioms ProjectedCensusFV2Projection.truncate_extend
#print axioms ProjectedCensusFV2Projection.truncate_surjective
#print axioms ProjectedCensusFV2Projection.truncateHom_surjective
#print axioms ProjectedCensusFV2Projection.coordinateProjection_surjective
#print axioms ProjectedCensusFV2Projection.coordinate_card
#print axioms ProjectedCensusFV2Projection.coordinate_spread
#print axioms ProjectedCensusFV2Projection.coordinate_survivor_bound
