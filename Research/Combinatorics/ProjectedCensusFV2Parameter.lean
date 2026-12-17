module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace ProjectedCensusFV2Parameter

section Search

variable {A : Type}

def firstGood (test : A → Bool) : List A → Option A
  | [] => none
  | x :: xs =>
      if test x then some x else firstGood test xs

def testsUsed (test : A → Bool) : List A → Nat
  | [] => 0
  | x :: xs =>
      if test x then 1 else 1 + testsUsed test xs

theorem firstGood_sound
    (test : A → Bool) (xs : List A) (a : A)
    (h : firstGood test xs = some a) :
    a ∈ xs ∧ test a = true := by
  induction xs with
  | nil =>
      simp [firstGood] at h
  | cons x xs ih =>
      by_cases hx : test x = true
      · simp [firstGood, hx] at h
        subst a
        exact ⟨by simp, hx⟩
      · have ht : firstGood test xs = some a := by
          simpa [firstGood, hx] using h
        obtain ⟨hm, hg⟩ := ih ht
        exact ⟨by simp [hm], hg⟩

theorem firstGood_complete
    (test : A → Bool) (xs : List A)
    (h : ∃ a ∈ xs, test a = true) :
    ∃ a, firstGood test xs = some a := by
  induction xs with
  | nil =>
      simp at h
  | cons x xs ih =>
      by_cases hx : test x = true
      · exact ⟨x, by simp [firstGood, hx]⟩
      · obtain ⟨a, ha, ht⟩ := h
        have hm : a ∈ xs := by
          rcases List.mem_cons.mp ha with he | he
          · subst a
            exact False.elim (hx ht)
          · exact he
        obtain ⟨b, hb⟩ := ih ⟨a, hm, ht⟩
        exact ⟨b, by simpa [firstGood, hx] using hb⟩

theorem firstGood_none
    (test : A → Bool) (xs : List A)
    (h : firstGood test xs = none) :
    ∀ a ∈ xs, test a ≠ true := by
  intro a ha ht
  obtain ⟨b, hb⟩ :=
    firstGood_complete test xs ⟨a, ha, ht⟩
  rw [h] at hb
  contradiction

theorem testsUsed_le
    (test : A → Bool) (xs : List A) :
    testsUsed test xs ≤ xs.length := by
  induction xs with
  | nil =>
      simp [testsUsed]
  | cons x xs ih =>
      by_cases hx : test x = true
      · simp [testsUsed, hx]
      · simp [testsUsed, hx]
        omega

end Search

section Field

variable {F : Type} [Field F]

def artin (x : F) : F := x ^ 2 + x

theorem artin_zero :
    artin (0 : F) = 0 := by
  simp [artin]

theorem artin_one
    (h : (1 : F) + 1 = 0) :
    artin (1 : F) = 0 := by
  simpa [artin] using h

theorem artin_not_injective
    (h : (1 : F) + 1 = 0) :
    ¬ Function.Injective (artin : F → F) := by
  intro hi
  have he : artin (0 : F) = artin (1 : F) := by
    rw [artin_zero, artin_one h]
  exact zero_ne_one (hi he)

theorem artin_not_surjective
    [Finite F]
    (h : (1 : F) + 1 = 0) :
    ¬ Function.Surjective (artin : F → F) := by
  intro hs
  exact artin_not_injective h
    (Finite.injective_iff_surjective.mpr hs)

theorem outside_exists
    [Finite F]
    (h : (1 : F) + 1 = 0) :
    ∃ a : F, ∀ x : F, artin x ≠ a := by
  classical
  by_contra hn
  apply artin_not_surjective h
  intro a
  by_contra ha
  apply hn
  exact ⟨a, fun x hx => ha ⟨x, hx⟩⟩

variable [DecidableEq F]

def outsideTest (a : F) : List F → Bool
  | [] => true
  | x :: xs =>
      decide (artin x ≠ a) && outsideTest a xs

theorem outsideTest_correct
    (a : F) (xs : List F) :
    outsideTest a xs = true ↔
      ∀ x ∈ xs, artin x ≠ a := by
  induction xs with
  | nil =>
      simp [outsideTest]
  | cons x xs ih =>
      simp [outsideTest, ih, List.mem_cons]

def selectParameter (xs : List F) : Option F :=
  firstGood (fun a => outsideTest a xs) xs

theorem selectParameter_sound
    (xs : List F)
    (complete : ∀ x : F, x ∈ xs)
    (a : F)
    (ha : selectParameter xs = some a) :
    ∀ x : F, x ^ 2 + x ≠ a := by
  have hg := firstGood_sound
    (fun b => outsideTest b xs) xs a ha
  have ho := (outsideTest_correct a xs).mp hg.2
  intro x
  exact ho x (complete x)

theorem selectParameter_complete
    [Finite F]
    (h : (1 : F) + 1 = 0)
    (xs : List F)
    (complete : ∀ x : F, x ∈ xs) :
    ∃ a, selectParameter xs = some a := by
  obtain ⟨a, ha⟩ := outside_exists h
  apply firstGood_complete
  refine ⟨a, complete a, ?_⟩
  apply (outsideTest_correct a xs).mpr
  intro x _
  exact ha x

theorem selectParameter_correct
    [Finite F]
    (h : (1 : F) + 1 = 0)
    (xs : List F)
    (complete : ∀ x : F, x ∈ xs) :
    ∃ a, selectParameter xs = some a ∧
      ∀ x : F, x ^ 2 + x ≠ a := by
  obtain ⟨a, ha⟩ :=
    selectParameter_complete h xs complete
  exact ⟨a, ha,
    selectParameter_sound xs complete a ha⟩

theorem parameter_candidate_bound
    (xs : List F) :
    testsUsed (fun a => outsideTest a xs) xs
      ≤ xs.length := by
  exact testsUsed_le _ _

def outsideTestsUsed (a : F) : List F → Nat
  | [] => 0
  | x :: xs =>
      if artin x = a then 1
      else 1 + outsideTestsUsed a xs

theorem outsideTestsUsed_le
    (a : F) (xs : List F) :
    outsideTestsUsed a xs ≤ xs.length := by
  induction xs with
  | nil =>
      simp [outsideTestsUsed]
  | cons x xs ih =>
      by_cases hx : artin x = a
      · simp [outsideTestsUsed, hx]
      · simp [outsideTestsUsed, hx]
        omega

def totalTests (xs : List F) : List F → Nat
  | [] => 0
  | a :: rest =>
      outsideTestsUsed a xs +
        if outsideTest a xs then 0
        else totalTests xs rest

theorem totalTests_le
    (xs candidates : List F) :
    totalTests xs candidates ≤
      candidates.length * xs.length := by
  induction candidates with
  | nil =>
      simp [totalTests]
  | cons a rest ih =>
      have hb := outsideTestsUsed_le a xs
      by_cases ha : outsideTest a xs = true
      · simp [totalTests, ha, Nat.succ_mul]
        omega
      · simp [totalTests, ha, Nat.succ_mul]
        omega

theorem parameter_comparison_bound
    (xs : List F) :
    totalTests xs xs ≤ xs.length * xs.length := by
  exact totalTests_le xs xs

end Field

end ProjectedCensusFV2Parameter

#print axioms ProjectedCensusFV2Parameter.firstGood_sound
#print axioms ProjectedCensusFV2Parameter.firstGood_complete
#print axioms ProjectedCensusFV2Parameter.firstGood_none
#print axioms ProjectedCensusFV2Parameter.testsUsed_le
#print axioms ProjectedCensusFV2Parameter.artin_zero
#print axioms ProjectedCensusFV2Parameter.artin_one
#print axioms ProjectedCensusFV2Parameter.artin_not_injective
#print axioms ProjectedCensusFV2Parameter.artin_not_surjective
#print axioms ProjectedCensusFV2Parameter.outside_exists
#print axioms ProjectedCensusFV2Parameter.outsideTest_correct
#print axioms ProjectedCensusFV2Parameter.selectParameter_sound
#print axioms ProjectedCensusFV2Parameter.selectParameter_complete
#print axioms ProjectedCensusFV2Parameter.selectParameter_correct
#print axioms ProjectedCensusFV2Parameter.parameter_candidate_bound
#print axioms ProjectedCensusFV2Parameter.outsideTestsUsed_le
#print axioms ProjectedCensusFV2Parameter.totalTests_le
#print axioms ProjectedCensusFV2Parameter.parameter_comparison_bound
