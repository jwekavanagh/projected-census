module
public import Mathlib.Data.List.ProdSigma
public import Research.Combinatorics.ProjectedCensusFV2Hash
public import Research.Combinatorics.ProjectedCensusFV2Existence
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.Polynomial.Degree.Units

@[expose] public section
namespace ProjectedCensusFV2Search

open Polynomial ProjectedCensusFV2Hash ProjectedCensusFV2Existence

abbrev Bits (b : Nat) := Fin b → ZMod 2
variable {b : Nat}

def vectors : (b : Nat) → List (Bits b)
  | 0 => [Fin.elim0]
  | b+1 =>
    let xs := vectors b
    xs.map (Fin.cons 0) ++ xs.map (Fin.cons 1)

theorem vectors_length (b : Nat) : (vectors b).length = 2^b := by
  induction b with
  | zero => rfl
  | succ b ih => simp [vectors, ih, pow_succ, Nat.mul_two]

theorem vectors_full (x : Bits b) : x ∈ vectors b := by
  induction b with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ b ih =>
    have eq : Fin.cons (x 0) (fun i : Fin b => x i.succ) = x := by
      funext i
      cases i using Fin.cases <;> simp
    rw [vectors, List.mem_append]
    rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (x 0) with h|h
    · rw [h] at eq
      exact Or.inl (List.mem_map.mpr ⟨_,ih _,eq⟩)
    · rw [h] at eq
      exact Or.inr (List.mem_map.mpr ⟨_,ih _,eq⟩)

def get (x : Bits b) (i : Nat) : ZMod 2 := if h : i < b then x ⟨i,h⟩ else 0

def convolution (x y : Bits b) (i : Nat) : ZMod 2 :=
  ∑ p ∈ Finset.antidiagonal i, get x p.1 * get y p.2

def matchesProduct (z x y : Bits b) : Bool :=
  (List.range (2*b+1)).all fun i =>
    decide ((if i = b then 1 else 0) + get z i = convolution x y i)

def test (z : Bits b) : Bool :=
  (vectors b).all fun x => (vectors b).all fun y => !(matchesProduct z x y)

def search (b : Nat) := (vectors b).find? test

noncomputable def candidate (z : Bits b) : (ZMod 2)[X] := X^b + poly z

theorem poly_bound (x : Bits b) : (poly x).natDegree ≤ b-1 :=
  natDegree_sum_le_of_forall_le _ _ fun j _ =>
    (natDegree_monomial_le _).trans (by omega)

theorem coeff_get (hb : 0 < b) (x : Bits b) (i : Nat) : (poly x).coeff i = get x i := by
  unfold get
  split
  next h => exact read_poly x ⟨i,h⟩
  next h => exact coeff_eq_zero_of_natDegree_lt (by have := poly_bound x; omega)

theorem candidate_spec (hb : 0 < b) (z : Bits b) :
    (candidate z).Monic ∧ (candidate z).natDegree = b := by
  have lt : (poly z).natDegree < b := by have := poly_bound z; omega
  have cmp : (poly z).natDegree < (X^b : (ZMod 2)[X]).natDegree := by rwa [natDegree_X_pow]
  exact ⟨monic_X_pow_add (by simpa using degree_lt_degree cmp),
    (natDegree_add_eq_left_of_natDegree_lt cmp).trans (natDegree_X_pow b)⟩

theorem product_spec (hb : 0 < b) (z x y : Bits b) :
    matchesProduct z x y = true ↔ candidate z = poly x * poly y := by
  have eq (i : Nat) : (poly x * poly y).coeff i = convolution x y i := by
    simp only [coeff_mul,coeff_get hb,convolution]
  simp only [matchesProduct,List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h
    ext i
    by_cases hi : i < 2*b+1
    · rw [eq, candidate,coeff_add,coeff_X_pow,coeff_get hb]
      exact h i hi
    · rw [coeff_eq_zero_of_natDegree_lt (by rw [(candidate_spec hb z).2]; omega)]
      exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le
        (by have := poly_bound x; have := poly_bound y; omega))).symm
  · intro h i _
    rw [← eq, ← h, candidate, coeff_add, coeff_X_pow, coeff_get hb]

theorem represent (hb : 0 < b) (p : (ZMod 2)[X]) (hp : p.natDegree < b) :
    ∃ x : Bits b, poly x = p := by
  refine ⟨fun i => p.coeff i.val,?_⟩
  ext i
  rw [coeff_get hb]
  unfold get
  split
  · rfl
  · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem test_spec (hb : 0 < b) (z : Bits b) :
    test z = true ↔ Irreducible (candidate z) := by
  obtain ⟨mon,deg⟩ := candidate_spec hb z
  simp only [test,List.all_eq_true,Bool.not_eq_true',← Bool.not_eq_true,product_spec hb]
  constructor
  · intro no
    refine ⟨not_isUnit_of_natDegree_pos _ (by omega),?_⟩
    intro p q eq
    by_contra! h
    have dp := natDegree_pos_of_not_isUnit_of_dvd_monic mon h.1 (dvd_of_mul_right_eq q eq.symm)
    have dq := natDegree_pos_of_not_isUnit_of_dvd_monic mon h.2 (dvd_of_mul_left_eq p eq.symm)
    have nz : p*q ≠ 0 := eq ▸ mon.ne_zero
    obtain ⟨np,nq⟩ := mul_ne_zero_iff.mp nz
    rw [eq, natDegree_mul np nq] at deg
    obtain ⟨x,rfl⟩ := represent hb p (by omega)
    obtain ⟨y,rfl⟩ := represent hb q (by omega)
    exact no x (vectors_full x) y (vectors_full y) eq
  · intro ir x _ y _ eq
    have nz : poly x * poly y ≠ 0 := eq ▸ mon.ne_zero
    obtain ⟨nx,ny⟩ := mul_ne_zero_iff.mp nz
    rw [eq,natDegree_mul nx ny] at deg
    have hx := poly_bound x
    have hy := poly_bound y
    rcases ir.isUnit_or_isUnit eq with u|u <;>
      have := natDegree_eq_zero_of_isUnit u <;> omega

theorem exhaustive (hb : 0 < b) (p : (ZMod 2)[X]) (mon : p.Monic) (deg : p.natDegree = b) :
    ∃ x : Bits b, candidate x = p := by
  refine ⟨fun j => p.coeff j.val,?_⟩
  ext i
  rw [candidate,coeff_add,coeff_X_pow,coeff_get hb]
  unfold get
  rcases lt_trichotomy i b with lt|eq|gt
  · simp [lt,lt.ne]
  · subst i
    simp [← deg,mon.coeff_natDegree]
  · simp [gt.ne',coeff_eq_zero_of_natDegree_lt (p := p) (n := i) (by omega)]

theorem found (hb : 0 < b) : ∃ z, search b = some z ∧ Irreducible (candidate z) := by
  unfold search
  cases h : (vectors b).find? test with
  | some z =>
    have pass := List.find?_some h
    exact ⟨z,rfl,(test_spec hb z).mp pass⟩
  | none =>
    obtain ⟨p,mon,irr,deg⟩ := modulus (ZMod 2) b hb
    obtain ⟨z,rfl⟩ := exhaustive hb p mon deg
    have fail := List.find?_eq_none.mp h z (vectors_full z)
    simp [(test_spec hb z).mpr irr] at fail

def select (b : Nat) : Bits b := (search b).getD (fun _ => 0)

theorem selected (hb : 0 < b) :
    (candidate (select b)).Monic ∧ Irreducible (candidate (select b)) ∧
      (candidate (select b)).natDegree = b := by
  obtain ⟨z,eq,ir⟩ := found hb
  unfold select
  rw [eq]
  exact ⟨(candidate_spec hb z).1,ir,(candidate_spec hb z).2⟩

theorem triple_count (b : Nat) :
    (vectors b ×ˢ (vectors b ×ˢ vectors b)).length = (2^b)^3 := by
  rw [List.length_product,List.length_product,vectors_length]
  ring

end ProjectedCensusFV2Search

#print axioms ProjectedCensusFV2Search.vectors
#print axioms ProjectedCensusFV2Search.vectors_length
#print axioms ProjectedCensusFV2Search.vectors_full
#print axioms ProjectedCensusFV2Search.get
#print axioms ProjectedCensusFV2Search.convolution
#print axioms ProjectedCensusFV2Search.matchesProduct
#print axioms ProjectedCensusFV2Search.test
#print axioms ProjectedCensusFV2Search.search
#print axioms ProjectedCensusFV2Search.candidate
#print axioms ProjectedCensusFV2Search.poly_bound
#print axioms ProjectedCensusFV2Search.coeff_get
#print axioms ProjectedCensusFV2Search.candidate_spec
#print axioms ProjectedCensusFV2Search.product_spec
#print axioms ProjectedCensusFV2Search.represent
#print axioms ProjectedCensusFV2Search.test_spec
#print axioms ProjectedCensusFV2Search.exhaustive
#print axioms ProjectedCensusFV2Search.found
#print axioms ProjectedCensusFV2Search.select
#print axioms ProjectedCensusFV2Search.selected
#print axioms ProjectedCensusFV2Search.triple_count
