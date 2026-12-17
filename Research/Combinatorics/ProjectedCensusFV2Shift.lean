module
public import Research.Combinatorics.ProjectedCensusFV2Search
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section
namespace ProjectedCensusFV2Shift

open Polynomial ProjectedCensusFV2Search ProjectedCensusFV2Hash
variable {b : Nat}

/-- Materialize the coordinates to avoid re-evaluating the previous shift. -/
def cache (x : Bits b) : Bits b :=
  let a := Vector.ofFn x
  fun i => a[i.val]

theorem cache_eq (x : Bits b) : cache x = x := by
  funext i
  simp [cache]

def shift (z x : Bits b) : Bits b :=
  cache fun i => (if i.val = 0 then 0 else get x (i.val-1)) - get x (b-1) * z i

theorem shift_poly (hb : 0 < b) (z x : Bits b) :
    poly (shift z x) = poly x * X - C (get x (b-1)) * candidate z := by
  ext i
  rw [coeff_get hb, coeff_sub, coeff_C_mul, candidate, coeff_add, coeff_X_pow, coeff_get hb]
  cases i with
  | zero =>
    rw [coeff_mul_X_zero]
    simp [ProjectedCensusFV2Search.get, hb, Ne.symm hb.ne', shift, cache_eq]
  | succ i =>
    rw [coeff_mul_X, coeff_get hb]
    rcases lt_trichotomy (i+1) b with lt|eq|gt
    · simp [ProjectedCensusFV2Search.get,lt,lt.ne,shift,cache_eq]
    · subst b
      simp [ProjectedCensusFV2Search.get]
    · have hi : ¬ i < b := by omega
      have hi' : ¬ i+1 < b := by omega
      simp [ProjectedCensusFV2Search.get,hi,hi',gt.ne']

noncomputable def value (z x : Bits b) : AdjoinRoot (candidate z) :=
  AdjoinRoot.mk (candidate z) (poly x)

theorem value_shift (hb : 0 < b) (z x : Bits b) :
    value z (shift z x) = value z x * AdjoinRoot.root (candidate z) := by
  simp only [value, shift_poly hb, map_sub, map_mul, AdjoinRoot.mk_self, mul_zero, sub_zero]
  rfl

theorem value_injective (hb : 0 < b) (z : Bits b) : Function.Injective (value z) := by
  obtain ⟨mon,deg⟩ := candidate_spec hb z
  have back (x : Bits b) :
      AdjoinRoot.modByMonicHom mon (value z x) = poly x := by
    rw [value, AdjoinRoot.modByMonicHom_mk, modByMonic_eq_self_iff mon]
    exact degree_lt_degree (by have := poly_bound x; omega)
  intro x y eq
  funext i
  rw [← read_poly x i, ← read_poly y i, ← back x, ← back y, eq]

theorem value_add (z x y : Bits b) :
    value z (x + y) = value z x + value z y := by
  simp only [value, poly, Pi.add_apply, map_add, Finset.sum_add_distrib]

theorem value_zero (z : Bits b) : value z 0 = 0 := by
  simp [value,poly]

def unit (b : Nat) : Bits b := fun i => if i.val = 0 then 1 else 0

theorem value_unit (hb : 0 < b) (z : Bits b) : value z (unit b) = 1 := by
  have h : poly (unit b) = 1 := by
    ext i
    rw [coeff_get hb, coeff_one]
    by_cases hi : i < b
    · simp [ProjectedCensusFV2Search.get,hi,unit]
    · simp [ProjectedCensusFV2Search.get,hi,show i ≠ 0 by omega]
  rw [value,h,map_one]

def multiply (z : Bits b) : (n : Nat) → Bits b → Bits n → Bits b
  | 0, _, _ => 0
  | n+1, x, y =>
    let rest := multiply z n (shift z x) (fun j => y j.succ)
    cache ((if y 0 = 0 then 0 else x) + rest)

theorem partial_product (hb : 0 < b) (z : Bits b) (n : Nat) (x : Bits b) (y : Bits n) :
    value z (multiply z n x y) =
      value z x * AdjoinRoot.mk (candidate z) (poly y) := by
  induction n generalizing x with
  | zero => simp [multiply,value_zero,poly]
  | succ n ih =>
    have split : poly y = C (y 0) + X * poly (fun j : Fin n => y j.succ) := by
      unfold poly
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, Fin.val_succ, ← C_mul_X_pow_eq_monomial, pow_zero, mul_one]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ]
      ac_rfl
    have base : value z (if y 0 = 0 then 0 else x) =
        value z x * AdjoinRoot.mk (candidate z) (C (y 0)) := by
      rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (y 0) with h|h <;>
        simp [h,value_zero]
    rw [multiply, cache_eq, value_add, base, ih, value_shift hb, split,
      map_add, map_mul, mul_add, mul_assoc]
    rfl

def mul (z x y : Bits b) := multiply z b x y

theorem value_mul (hb : 0 < b) (z x y : Bits b) :
    value z (mul z x y) = value z x * value z y :=
  partial_product hb z b x y

def inverse (z x : Bits b) : Bits b :=
  ((vectors b).find? fun y => decide (mul z x y = unit b)).getD 0

theorem inv_zero (hb : 0 < b) (z : Bits b) : inverse z 0 = 0 := by
  have nz : ∀ y, mul z 0 y ≠ unit b := by
    intro y eq
    have h := congrArg (value z) eq
    rw [value_mul hb, value_zero, zero_mul, value_unit hb] at h
    have hne : unit b ≠ 0 := by
      intro h
      have := congrFun h ⟨0,hb⟩
      simp [unit] at this
    exact hne (value_injective hb z (by rw [value_unit hb, value_zero,h]))
  unfold inverse
  rw [List.find?_eq_none.mpr (by simp [nz])]
  rfl

theorem inverse_spec (hb : 0 < b) (z : Bits b) (irr : Irreducible (candidate z))
    (x : Bits b) (hx : x ≠ 0) : mul z x (inverse z x) = unit b := by
  let _ : Fact (Irreducible (candidate z)) := ⟨irr⟩
  have nz : value z x ≠ 0 := fun h => hx (value_injective hb z (h.trans (value_zero z).symm))
  have inj : Function.Injective (mul z x) := by
    intro y w e
    have h := congrArg (value z) e
    rw [value_mul hb, value_mul hb] at h
    exact value_injective hb z (mul_left_cancel₀ nz h)
  obtain ⟨y,hy⟩ := (Finite.surjective_of_injective inj) (unit b)
  unfold inverse
  cases h : (vectors b).find? (fun t => decide (mul z x t = unit b)) with
  | none =>
    have fail := List.find?_eq_none.mp h y (vectors_full y)
    simp [hy] at fail
  | some t =>
    simpa using List.find?_some h

end ProjectedCensusFV2Shift

#print axioms ProjectedCensusFV2Shift.cache
#print axioms ProjectedCensusFV2Shift.cache_eq
#print axioms ProjectedCensusFV2Shift.shift
#print axioms ProjectedCensusFV2Shift.shift_poly
#print axioms ProjectedCensusFV2Shift.value
#print axioms ProjectedCensusFV2Shift.value_shift
#print axioms ProjectedCensusFV2Shift.value_injective
#print axioms ProjectedCensusFV2Shift.value_add
#print axioms ProjectedCensusFV2Shift.value_zero
#print axioms ProjectedCensusFV2Shift.unit
#print axioms ProjectedCensusFV2Shift.value_unit
#print axioms ProjectedCensusFV2Shift.multiply
#print axioms ProjectedCensusFV2Shift.partial_product
#print axioms ProjectedCensusFV2Shift.mul
#print axioms ProjectedCensusFV2Shift.value_mul
#print axioms ProjectedCensusFV2Shift.inverse
#print axioms ProjectedCensusFV2Shift.inv_zero
#print axioms ProjectedCensusFV2Shift.inverse_spec
