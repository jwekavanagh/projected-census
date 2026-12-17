module
public import Research.Combinatorics.ProjectedCensusFV2Rational

@[expose] public section
namespace ProjectedCensusFV2Array

open Polynomial ProjectedCensusFV2Rational ProjectedCensusFV2Reciprocal
variable {F : Type} [Field F]

def store (d : Nat) (f : Nat → F) : Nat → F :=
  let v := Vector.ofFn (fun i : Fin (d+1) => f i.val)
  fun i => if h : i < d+1 then v[i] else 0

def Represents (f : Nat → F) (p : F[X]) : Prop := ∀ i, f i = p.coeff i

theorem stored (d : Nat) {p : F[X]} (degree : p.natDegree ≤ d)
    {f : Nat → F} (h : Represents f p) : Represents (store d f) p := by
  intro i
  by_cases hi : i < d+1
  · simp [store,show i ≤ d by omega,h i]
  · simp [store,show ¬i ≤ d by omega,coeff_eq_zero_of_natDegree_lt (show p.natDegree < i by omega)]

def product (x y : Nat → F) (i : Nat) :=
  ∑ j ∈ Finset.antidiagonal i, x j.1 * y j.2

theorem product_spec {p q : F[X]} {x y : Nat → F}
    (hx : Represents x p) (hy : Represents y q) :
    Represents (product x y) (p*q) := by
  intro i
  unfold Represents at hx hy
  simp only [product,coeff_mul,hx,hy]

def build (F : Type) [Field F] : Nat → (Nat → F) × (Nat → F)
  | 0 => (fun i => if i = 1 then 1 else 0, fun i => if i = 0 then 1 else 0)
  | n+1 =>
    let p := build F n
    let d := 2^(n+1)
    (store d fun i => product p.1 p.1 i + product p.2 p.2 i, store d (product p.1 p.2))

theorem build_spec (F : Type) [Field F] (n : Nat) :
    Represents (build F n).1 (pair F n).1 ∧ Represents (build F n).2 (pair F n).2 := by
  induction n with
  | zero =>
    constructor <;> intro i <;> simp [build,pair,coeff_X,coeff_one,eq_comm]
  | succ n ih =>
    obtain ⟨_,du,dv⟩ := ProjectedCensusFV2Rational.degree F (n+1)
    simp only [build]
    refine ⟨stored _ du.le ?_,stored _ dv.le (product_spec ih.1 ih.2)⟩
    intro i
    change product (build F n).1 (build F n).1 i + product (build F n).2 (build F n).2 i =
      ((pair F n).1 ^ 2 + (pair F n).2 ^ 2).coeff i
    rw [product_spec ih.1 ih.1 i, product_spec ih.2 ih.2 i,coeff_add,sq,sq]

def coefficients (a : F) (n : Nat) : Nat → F :=
  let p := build F n
  store (2^n) (fun i => p.1 i - a * p.2 i)

theorem coefficients_spec (a : F) (n : Nat) :
    Represents (coefficients a n) (modulus a n) := by
  obtain ⟨hu,hv⟩ := build_spec F n
  unfold coefficients
  apply stored _ (modulus_spec a n).2.le
  intro i
  simp only [modulus,coeff_sub,coeff_C_mul,hu i,hv i]

def relative [DecidableEq F] (xs : List F) (n : Nat) := coefficients (initial xs) n

theorem relative_spec [Fintype F] [DecidableEq F] (two : (1 : F) + 1 = 0)
    (xs : List F) (full : ∀ x, x ∈ xs) (n : Nat) :
    ∃ E : F[X], Represents (relative xs n) E ∧ E.Monic ∧ Irreducible E ∧ E.natDegree = 2^n := by
  obtain ⟨ha,hi⟩ := initial_spec two xs full
  obtain ⟨mon,deg⟩ := modulus_spec (initial xs) n
  exact ⟨_,coefficients_spec _ _,mon,irreducible two _ ha hi n,deg⟩

end ProjectedCensusFV2Array

#print axioms ProjectedCensusFV2Array.store
#print axioms ProjectedCensusFV2Array.Represents
#print axioms ProjectedCensusFV2Array.stored
#print axioms ProjectedCensusFV2Array.product
#print axioms ProjectedCensusFV2Array.product_spec
#print axioms ProjectedCensusFV2Array.build
#print axioms ProjectedCensusFV2Array.build_spec
#print axioms ProjectedCensusFV2Array.coefficients
#print axioms ProjectedCensusFV2Array.coefficients_spec
#print axioms ProjectedCensusFV2Array.relative
#print axioms ProjectedCensusFV2Array.relative_spec
