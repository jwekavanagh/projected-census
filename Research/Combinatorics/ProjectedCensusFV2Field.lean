import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ProjectedCensusFV2Field
open Polynomial
open scoped Polynomial

variable {K : Type*} [Field K]

def artin (x : K) : K := x^2 + x

theorem artin_add (h2 : (1 : K) + 1 = 0) (x y : K) :
    artin (x+y) = artin x + artin y := by
  unfold artin
  linear_combination (x*y)*h2

theorem artin_kernel (h2 : (1 : K) + 1 = 0) (x : K) :
    artin x = 0 ↔ x = 0 ∨ x = 1 := by
  constructor
  · intro h
    have hz : x*(x+1) = 0 := by
      unfold artin at h
      linear_combination h
    rcases mul_eq_zero.mp hz with hx | hx
    · exact Or.inl hx
    · right
      linear_combination hx - h2
  · rintro (rfl | rfl)
    · simp [artin]
    · simpa [artin] using h2

theorem artin_not_surjective [Finite K] (h2 : (1 : K) + 1 = 0) :
    ¬ Function.Surjective (artin : K → K) := by
  intro hs
  have hi := Finite.injective_iff_surjective.mpr hs
  have hz : artin (0 : K) = artin 1 := by simp [artin, h2]
  exact zero_ne_one (hi hz)

theorem exists_outside [Finite K] (h2 : (1 : K) + 1 = 0) :
    ∃ c : K, ∀ x : K, artin x ≠ c := by
  classical
  by_contra h
  apply artin_not_surjective h2
  intro c
  by_contra hc
  exact h ⟨c, fun x hx => hc ⟨x,hx⟩⟩

-- Mathematical specification only; not used by the executable scan.
def binarySums : List K → List K
  | [] => [0]
  | b :: bs => binarySums bs ++ (binarySums bs).map (fun x => b+x)

theorem sums_in_image (h2 : (1 : K) + 1 = 0) (bs : List K)
    (h : ∀ b ∈ bs, ∃ u, artin u = b) :
    ∀ x ∈ binarySums bs, ∃ u, artin u = x := by
  induction bs with
  | nil =>
    intro x hx
    have hx0 : x = 0 := by simpa [binarySums] using hx
    subst x
    exact ⟨0, by simp [artin]⟩
  | cons b bs ih =>
    have ht : ∀ b' ∈ bs, ∃ u, artin u = b' :=
      fun b' hb' => h b' (List.mem_cons_of_mem _ hb')
    obtain ⟨u,hu⟩ := h b (by simp)
    intro x hx
    rw [binarySums] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ih ht x hx
    · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,hv⟩ := ih ht y hy
      exact ⟨u+v, by rw [artin_add h2,hu,hv]⟩

-- A true test result means that a linear system has a solution.
-- The test itself is an explicit input, not a field enumeration.
def firstOutside (test : K → Bool) : List K → Option K
  | [] => none
  | b :: bs => if test b then firstOutside test bs else some b

def testsUsed (test : K → Bool) : List K → Nat
  | [] => 0
  | b :: bs => if test b then 1 + testsUsed test bs else 1

theorem testsUsed_le (test : K → Bool) (bs : List K) :
    testsUsed test bs ≤ bs.length := by
  induction bs with
  | nil => simp [testsUsed]
  | cons b bs ih =>
    cases hb : test b <;> simp [testsUsed,hb] <;> omega

theorem firstOutside_sound (test : K → Bool) (bs : List K) (c : K)
    (h : firstOutside test bs = some c) :
    c ∈ bs ∧ test c = false := by
  induction bs with
  | nil => simp [firstOutside] at h
  | cons b bs ih =>
    cases hb : test b with
    | false =>
      have hc : b = c := by simpa [firstOutside,hb] using h
      subst c
      exact ⟨by simp,hb⟩
    | true =>
      have ht : firstOutside test bs = some c := by simpa [firstOutside,hb] using h
      obtain ⟨hm,hf⟩ := ih ht
      exact ⟨List.mem_cons_of_mem _ hm,hf⟩

theorem firstOutside_none (test : K → Bool) (bs : List K)
    (h : firstOutside test bs = none) : ∀ b ∈ bs, test b = true := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    cases hb : test b with
    | false => simp [firstOutside,hb] at h
    | true =>
      have ht : firstOutside test bs = none := by simpa [firstOutside,hb] using h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact ih ht x hx

theorem firstOutside_complete [Finite K] (h2 : (1 : K) + 1 = 0)
    (bs : List K) (spans : ∀ x : K, x ∈ binarySums bs)
    (test : K → Bool) (spec : ∀ b, test b = true ↔ ∃ u, artin u = b) :
    ∃ c, firstOutside test bs = some c ∧ c ∈ bs ∧ ∀ x, artin x ≠ c := by
  cases h : firstOutside test bs with
  | none =>
    exfalso
    obtain ⟨c,hc⟩ := exists_outside h2
    obtain ⟨u,hu⟩ := sums_in_image h2 bs
      (fun b hb => (spec b).mp (firstOutside_none test bs h b hb)) c (spans c)
    exact hc u hu
  | some c =>
    obtain ⟨hm,hf⟩ := firstOutside_sound test bs c h
    refine ⟨c,rfl,hm,?_⟩
    intro x hx
    have ht := (spec c).mpr ⟨x,hx⟩
    rw [hf] at ht
    contradiction

noncomputable def quadratic (c : K) : K[X] := X^2 + X + C c

theorem quadratic_degree (c : K) : (quadratic c).natDegree = 2 := by
  have hlt : (X + C c : K[X]).natDegree < (X^2 : K[X]).natDegree := by
    simp
  calc
    (quadratic c).natDegree = (X^2 + (X + C c) : K[X]).natDegree := by
      rw [quadratic, add_assoc]
    _ = (X^2 : K[X]).natDegree := natDegree_add_eq_left_of_natDegree_lt hlt
    _ = 2 := by simp

theorem quadratic_monic (c : K) : (quadratic c).Monic := by
  apply monic_of_natDegree_le_of_coeff_eq_one 2
  · rw [quadratic_degree]
  · simp [quadratic, coeff_add, coeff_X_pow, coeff_X, coeff_C]

theorem quadratic_irreducible (h2 : (1 : K) + 1 = 0) (c : K)
    (outside : ∀ x, artin x ≠ c) : Irreducible (quadratic c) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [quadratic_degree]
    simp
  · intro x hx
    have he : artin x + c = 0 := by
      simpa [IsRoot.def,quadratic,artin] using hx
    apply outside x
    linear_combination he - c*h2

theorem scan_irreducible [Finite K] (h2 : (1 : K) + 1 = 0)
    (bs : List K) (spans : ∀ x : K, x ∈ binarySums bs)
    (test : K → Bool) (spec : ∀ b, test b = true ↔ ∃ u, artin u = b) :
    ∃ c, firstOutside test bs = some c ∧ (quadratic c).Monic ∧
      (quadratic c).natDegree = 2 ∧ Irreducible (quadratic c) ∧
      testsUsed test bs ≤ bs.length := by
  obtain ⟨c,h,_,hc⟩ := firstOutside_complete h2 bs spans test spec
  exact ⟨c,h,quadratic_monic c,quadratic_degree c,
    quadratic_irreducible h2 c hc,testsUsed_le test bs⟩

-- Algebraic quotient dimension; this is not an executable field encoding.
theorem quadratic_finrank (c : K) :
    Module.finrank K (AdjoinRoot (quadratic c)) = 2 := by
  change Module.finrank K (K[X] ⧸ Ideal.span {quadratic c}) = 2
  rw [finrank_quotient_span_eq_natDegree,quadratic_degree]

end ProjectedCensusFV2Field

#print axioms ProjectedCensusFV2Field.artin_add
#print axioms ProjectedCensusFV2Field.artin_kernel
#print axioms ProjectedCensusFV2Field.artin_not_surjective
#print axioms ProjectedCensusFV2Field.exists_outside
#print axioms ProjectedCensusFV2Field.sums_in_image
#print axioms ProjectedCensusFV2Field.testsUsed_le
#print axioms ProjectedCensusFV2Field.firstOutside_sound
#print axioms ProjectedCensusFV2Field.firstOutside_none
#print axioms ProjectedCensusFV2Field.firstOutside_complete
#print axioms ProjectedCensusFV2Field.quadratic_degree
#print axioms ProjectedCensusFV2Field.quadratic_monic
#print axioms ProjectedCensusFV2Field.quadratic_irreducible
#print axioms ProjectedCensusFV2Field.scan_irreducible
#print axioms ProjectedCensusFV2Field.quadratic_finrank
