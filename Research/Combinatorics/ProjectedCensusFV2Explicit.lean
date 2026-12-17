module
public import Mathlib.Algebra.Field.MinimalAxioms
public import Research.Combinatorics.ProjectedCensusFV2Shift
public import Research.Combinatorics.ProjectedCensusFV2Coordinates
public import Research.Combinatorics.ProjectedCensusFV2Exact

@[expose] public section
namespace ProjectedCensusFV2Explicit

open ProjectedCensusFV2Search ProjectedCensusFV2Shift ProjectedCensusFV2Exact
open ProjectedCensusFV2Coordinates ProjectedCensusFV2Projection ProjectedCensusFV2Enumeration
open ProjectedCensusFV2Masks ProjectedCensusFV2Original
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G

variable {b : Nat}

theorem associative (hb : 0 < b) (z x y w : Bits b) :
    mul z (mul z x y) w = mul z x (mul z y w) := by
  apply value_injective hb z
  simp only [value_mul hb,mul_assoc]

theorem commutative (hb : 0 < b) (z x y : Bits b) :
    mul z x y = mul z y x := by
  apply value_injective hb z
  rw [value_mul hb,value_mul hb,mul_comm]

theorem distributive (hb : 0 < b) (z x y w : Bits b) :
    mul z x (y+w) = mul z x y + mul z x w := by
  apply value_injective hb z
  simp only [value_mul hb,value_add,mul_add]

theorem neutral (hb : 0 < b) (z x : Bits b) :
    mul z (unit b) x = x := by
  apply value_injective hb z
  rw [value_mul hb,value_unit hb,one_mul]

theorem distinct (hb : 0 < b) : unit b ≠ 0 := by
  intro h
  have := congrFun h ⟨0,hb⟩
  simp [unit] at this

/-- Keep this structure local. The ordinary pointwise product on functions
is different from multiplication modulo the selected polynomial. -/
@[instance_reducible]
def binaryField (hb : 0 < b) (z : Bits b) (irr : Irreducible (candidate z)) : Field (Bits b) :=
  letI : Mul (Bits b) := ⟨mul z⟩
  letI : One (Bits b) := ⟨unit b⟩
  letI : Inv (Bits b) := ⟨inverse z⟩
  Field.ofMinimalAxioms (Bits b) add_assoc zero_add neg_add_cancel
    (associative hb z) (commutative hb z) (neutral hb z)
    (inverse_spec hb z irr) (ProjectedCensusFV2Shift.inv_zero hb z)
    (distributive hb z) ⟨unit b,0,distinct hb⟩

def order (b : Nat) : Fin (2^b) ≃ Bits b :=
  let nd := complete_length_nodup (vectors b) vectors_full
    ((vectors_length b).trans (coordinate_card b).symm)
  (finCongr (vectors_length b).symm).trans (listIndex _ nd vectors_full)

def data (b : Nat) (hb : 0 < b) : Data b where
  F := Bits b
  field := binaryField hb (ProjectedCensusFV2Search.select b) (selected hb).2.1
  finite := Fintype.ofEquiv _ (order b)
  dec := inferInstance
  two := by
    change unit b + unit b = (0 : Bits b)
    funext i
    exact (show ∀ a : ZMod 2, a+a = 0 by decide) _
  index := order b
  coords := { Equiv.refl _ with map_add' := fun _ _ => rfl }

def parameters (d k : Nat) := data (dimension d k) (by unfold dimension; omega)

def family (d k : Nat) := hashes d k (parameters d k)

theorem family_spec (d k : Nat) (hd : 1 ≤ d) (hk : 1 ≤ k) :
    (family d k).length ≤ 64*d^2*(2^k)^4 ∧
    (∀ h ∈ family d k, ∀ x y, h (fun j => x j ^^ y j) = h x + h y) ∧
    ∀ T : Finset (Fin d → Bool), 2*(2^k)^2 ≤ T.card →
      ∃ h ∈ family d k, ∀ z, ∃ x ∈ T, h x = z :=
  hash_family d k hd hk (parameters d k)

def enumerate (arity : Verifier → Nat)
    (comp : (s : Verifier) → List (List Bool) → Coordinates (arity s)) : CircuitList :=
  fun s d => candidates s d _ (parameters d (arity s)) (comp s)

theorem enumeration (arity : Verifier → Nat) (positive : ∀ s, 1 ≤ arity s)
    (comp : (s : Verifier) → List (List Bool) → Coordinates (arity s))
    (ok : ∀ s, Excludes readBit (arity s) (envelope s) (comp s)) :
    Covers (enumerate arity comp) ∧
    ∀ s d, d ≤ s.n →
      (enumerate arity comp s d).length < 2*(2^arity s)^2 ∧
      ∀ x ∈ enumerate arity comp s d, x.length = d := by
  have h := fun s d hd =>
    candidates_spec s d _ hd (positive s) (parameters d (arity s)) (comp s) (ok s)
  exact ⟨fun s d hd => (h s d hd).2.2, fun s d hd => ⟨(h s d hd).1,(h s d hd).2.1⟩⟩

end ProjectedCensusFV2Explicit

#print axioms ProjectedCensusFV2Explicit.associative
#print axioms ProjectedCensusFV2Explicit.commutative
#print axioms ProjectedCensusFV2Explicit.distributive
#print axioms ProjectedCensusFV2Explicit.neutral
#print axioms ProjectedCensusFV2Explicit.distinct
#print axioms ProjectedCensusFV2Explicit.binaryField
#print axioms ProjectedCensusFV2Explicit.order
#print axioms ProjectedCensusFV2Explicit.data
#print axioms ProjectedCensusFV2Explicit.parameters
#print axioms ProjectedCensusFV2Explicit.family
#print axioms ProjectedCensusFV2Explicit.family_spec
#print axioms ProjectedCensusFV2Explicit.enumerate
#print axioms ProjectedCensusFV2Explicit.enumeration
