module
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.CharP.Lemmas
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.PrimitiveElement

public section
namespace ProjectedCensusFV2Existence

open Polynomial

theorem modulus (F : Type) [Field F] [Finite F] [CharP F 2] (s : Nat) (hs : 0 < s) :
    ∃ E : F[X], E.Monic ∧ Irreducible E ∧ E.natDegree = s := by
  let _ : NeZero s := ⟨hs.ne'⟩
  let B := Field.powerBasisOfFiniteOfSeparable F (FiniteField.Extension F 2 s)
  exact ⟨minpoly F B.gen, minpoly.monic B.isIntegral_gen, minpoly.irreducible B.isIntegral_gen,
    B.natDegree_minpoly.trans (B.finrank.symm.trans (FiniteField.finrank_extension F 2 s))⟩

private def bit (x : ZMod 2) : Bool := decide (x ≠ 0)

private theorem bit_add (x y : ZMod 2) : bit (x+y) = (bit x != bit y) := by
  revert x y
  decide

private theorem bit_inj : Function.Injective bit := by
  intro x y
  revert x y
  decide

theorem binary_field (b : Nat) (hb : 0 < b) :
    ∃ F : Type, ∃ _field : Field F, ∃ _finite : Fintype F, CharP F 2 ∧
      Fintype.card F = 2^b ∧ ∃ enc : F → Fin b → Bool, Function.Injective enc ∧
      ∀ x y i, enc (x+y) i = (enc x i != enc y i) := by
  let F := GaloisField 2 b
  let _ : Fintype F := Fintype.ofFinite F
  let B := Module.finBasisOfFinrankEq (ZMod 2) F (GaloisField.finrank 2 hb.ne')
  let e := B.equivFun
  refine ⟨F, inferInstance, inferInstance, inferInstance, ?_,
    (fun x i => bit (e x i)), ?_, ?_⟩
  · rw [Fintype.card_eq_nat_card]
    exact GaloisField.card 2 b hb.ne'
  · intro x y h
    exact e.injective (funext fun i => bit_inj (congrFun h i))
  · intro x y i
    simp only [map_add, Pi.add_apply, bit_add]

end ProjectedCensusFV2Existence

#print axioms ProjectedCensusFV2Existence.modulus
#print axioms ProjectedCensusFV2Existence.binary_field
