module
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Algebra.Polynomial.Roots

/-! Candidate proof of the finite-cardinality and polynomial-root parts of
Section 3. This is not yet the constructive finite-field/projection theorem. -/
@[expose] public section
namespace ProjectedCensusFV2A
open Polynomial
open scoped Polynomial

-- Replacing rows by a spanning independent completion cannot lose labels.
theorem image_refinement {X Y Z : Type*} [DecidableEq Y] [DecidableEq Z]
    (S : Finset X) (raw : X → Y) (completed : X → Z) (recover : Z → Y)
    (h : ∀ x ∈ S, raw x = recover (completed x)) :
    (S.image raw).card ≤ (S.image completed).card := by
  have he : S.image raw = (S.image completed).image recover := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,hxy⟩ := Finset.mem_image.mp hy
      exact Finset.mem_image.mpr ⟨completed x,Finset.mem_image.mpr ⟨x,hx,rfl⟩,
        (h x hx).symm.trans hxy⟩
    · intro hy
      obtain ⟨z,hz,hzy⟩ := Finset.mem_image.mp hy
      obtain ⟨x,hx,hxz⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨x,hx,(h x hx).trans ((congrArg recover hxz).trans hzy)⟩
  rw [he]
  exact Finset.card_image_le

-- The base-s digit encoding used after reduction modulo E.
theorem digit_unique (s a b c d : Nat) (ha : a < s) (hc : c < s)
    (h : a + s*b = c + s*d) : a=c ∧ b=d := by
  have hbd : b=d := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have ht := Nat.mul_le_mul_left s (show b+1 ≤ d by omega)
      rw [Nat.mul_add,Nat.mul_one] at ht
      omega
    · have ht := Nat.mul_le_mul_left s (show d+1 ≤ b by omega)
      rw [Nat.mul_add,Nat.mul_one] at ht
      omega
  subst d
  exact ⟨by omega,rfl⟩

def exponent (s a b c d : Nat) : Nat := a+s*(b+s*(c+s*d))

theorem exponent_injective (s a b c d a' b' c' d' : Nat)
    (ha : a < s) (hb : b < s) (hc : c < s)
    (ha' : a' < s) (hb' : b' < s) (hc' : c' < s)
    (h : exponent s a b c d = exponent s a' b' c' d') :
    a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  obtain ⟨h₁,h₂⟩ := digit_unique s _ _ _ _ ha ha' h
  obtain ⟨h₃,h₄⟩ := digit_unique s _ _ _ _ hb hb' h₂
  obtain ⟨h₅,h₆⟩ := digit_unique s _ _ _ _ hc hc' h₄
  exact ⟨h₁,h₃,h₅,h₆⟩

-- Used both before coefficient reduction and after base-s substitution.
theorem polynomial_zero_of_many_roots {F : Type*} [Field F] [DecidableEq F]
    (P : F[X]) (S : Finset F) (hdeg : P.natDegree < S.card)
    (hvanish : ∀ x ∈ S, P.eval x = 0) : P=0 := by
  by_contra hn
  have hs : S ⊆ P.roots.toFinset := by
    intro x hx
    apply Multiset.mem_toFinset.mpr
    rw [Polynomial.mem_roots hn, Polynomial.IsRoot.def]
    exact hvanish x hx
  have hc := Finset.card_le_card hs
  have hr := Multiset.toFinset_card_le P.roots
  have hd := Polynomial.card_roots' P
  omega

-- Parameter inequalities for the first interpolation stage.
theorem interpolation_budget (s : Nat) (hs : 2 ≤ s) :
    (16*s^2/2)*s^4 ≥ (16*s^2)*s^3 ∧
    16*s^2/2 - 1 + 4*(s-1)^2 < 16*s^2 := by
  have hd : 16*s^2/2 = 8*s^2 := by
    have he : 16*s^2 = (8*s^2)*2 := by ring
    rw [he]
    omega
  rw [hd]
  have hmul := Nat.mul_le_mul_left (8*s^5) hs
  constructor
  · calc
      (16*s^2)*s^3 = (8*s^5)*2 := by ring
      _ ≤ (8*s^5)*s := hmul
      _ = (8*s^2)*s^4 := by ring
  · have hsq : (s-1)^2 ≤ s^2 := Nat.pow_le_pow_left (by omega) _
    have hmul' := Nat.mul_le_mul_left 4 hsq
    have hp : 0 < s^2 := by positivity
    omega

end ProjectedCensusFV2A
#print axioms ProjectedCensusFV2A.image_refinement
#print axioms ProjectedCensusFV2A.digit_unique
#print axioms ProjectedCensusFV2A.exponent_injective
#print axioms ProjectedCensusFV2A.polynomial_zero_of_many_roots
#print axioms ProjectedCensusFV2A.interpolation_budget
