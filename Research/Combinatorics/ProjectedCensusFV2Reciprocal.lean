module
public import Research.Combinatorics.ProjectedCensusFV2Parameter
public import Research.Combinatorics.ProjectedCensusFV2RecursiveField
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ProjectedCensusFV2Reciprocal

open ProjectedCensusFV2Parameter ProjectedCensusFV2QuadraticField
open ProjectedCensusFV2RecursiveField

variable {F : Type} [Field F]

def Outside (a : F) := ∀ x : F, artin x ≠ a

theorem nonzero {a : F} (h : Outside a) : a ≠ 0 :=
  fun e => h 0 (artin_zero.trans e.symm)

theorem artin_sum (two : (1 : F) + 1 = 0) (x y : F) :
    artin (x+y) = artin x + artin y := by
  unfold artin
  have h : (2 : F) = 0 := by rw [← one_add_one_eq_two,two]
  rw [add_sq,h]
  ring

theorem reciprocal_exists [Finite F] (two : (1 : F) + 1 = 0) :
    ∃ a : F, Outside a ∧ Outside a⁻¹ := by
  classical
  obtain ⟨u,hu⟩ := outside_exists two
  by_contra fail
  have stable (a : {t : F // Outside t}) : Outside (a.val⁻¹ + u) := by
    have ha : ¬ Outside a.val⁻¹ := fun h => fail ⟨_,a.property,h⟩
    unfold Outside at ha
    push Not at ha
    obtain ⟨y,hy⟩ := ha
    intro x hx
    apply hu (x+y)
    rw [artin_sum two,hx,hy,add_comm _ u,add_assoc,
      ProjectedCensusFV2Quadratic.char_two_add two,add_zero]
  let f : {t : F // Outside t} → {t : F // Outside t} := fun a => ⟨_,stable a⟩
  have inj : Function.Injective f := by
    intro a b e
    exact Subtype.ext (inv_injective (add_right_cancel (congrArg Subtype.val e)))
  obtain ⟨a,ea⟩ := Finite.surjective_of_injective inj ⟨u,hu⟩
  have he : a.val⁻¹ + u = u := congrArg Subtype.val ea
  exact inv_ne_zero (nonzero a.property) (add_right_cancel (he.trans (zero_add u).symm))

def initial [DecidableEq F] (xs : List F) : F :=
  (firstGood (fun a => outsideTest a xs && outsideTest a⁻¹ xs) xs).getD 0

theorem initial_spec [Finite F] [DecidableEq F] (two : (1 : F) + 1 = 0)
    (xs : List F) (full : ∀ x, x ∈ xs) :
    Outside (initial xs) ∧ Outside (initial xs)⁻¹ := by
  let test := fun a => outsideTest a xs && outsideTest a⁻¹ xs
  have spec (a : F) : test a = true ↔ Outside a ∧ Outside a⁻¹ := by
    simp [test,outsideTest_correct,Outside,full]
  obtain ⟨a,ha⟩ := reciprocal_exists two
  obtain ⟨c,hc⟩ := firstGood_complete test xs ⟨a,full a,(spec a).mpr ha⟩
  change Outside ((firstGood test xs).getD 0) ∧ Outside ((firstGood test xs).getD 0)⁻¹
  rw [hc]
  exact (spec c).mp (firstGood_sound test xs c hc).2

theorem outside_square (two : (1 : F) + 1 = 0) {a : F} (ha : Outside a) : Outside (a^2) := by
  intro x hx
  apply ha (x+a)
  rw [artin_sum two,hx]
  unfold artin
  rw [← add_assoc,ProjectedCensusFV2Quadratic.char_two_add two,zero_add]

theorem extend_outside (two : (1 : F) + 1 = 0) {c : F} (hc : Outside c)
    (x y : F) (hy : Outside y) :
    letI := extensionField two c hc
    Outside (ofPair (a := c) (x,y)) := by
  let _ := extensionField two c hc
  intro t ht
  have h := congrArg (fun z : Extension c => (toPair z).2) ht
  unfold artin at h
  exact hy (toPair t).2 ((artin_second_coordinate two c hc t).symm.trans h)

def embed (two : (1 : F) + 1 = 0) {c : F} (hc : Outside c) :
    letI := extensionField two c hc
    F →+* Extension c :=
  letI := extensionField two c hc
  { toFun := fun x => ofPair (x,0)
    map_one' := rfl
    map_zero' := rfl
    map_add' := by
      intro x y
      apply toPair_injective
      change (x+y, (0:F)) = ProjectedCensusFV2Quadratic.qadd (x,0) (y,0)
      simp [ProjectedCensusFV2Quadratic.qadd]
    map_mul' := by
      intro x y
      apply toPair_injective
      change (x*y, (0:F)) = ProjectedCensusFV2Quadratic.qmul c (x,0) (y,0)
      simp [ProjectedCensusFV2Quadratic.qmul] }

theorem next_spec (two : (1 : F) + 1 = 0) (a : F) (ha : Outside a)
    (hi : Outside a⁻¹) :
    let c := a⁻¹ ^ 2
    let hc := outside_square two hi
    letI := extensionField two c hc
    let x := ofPair (a := c) (0,a)
    Outside x ∧ Outside x⁻¹ ∧ x + x⁻¹ = embed two hc a := by
  let c := a⁻¹ ^ 2
  let hc := outside_square two hi
  let _ := extensionField two c hc
  let x := ofPair (a := c) (0,a)
  have hx : x⁻¹ = ofPair (a,a) := by
    apply inv_eq_of_mul_eq_one_right
    apply toPair_injective
    change ProjectedCensusFV2Quadratic.qmul c (0,a) (a,a) = (1,0)
    have he : c*a*a = 1 := by
      unfold c
      rw [mul_assoc,← sq,← mul_pow,inv_mul_cancel₀ (nonzero ha),one_pow]
    simp [ProjectedCensusFV2Quadratic.qmul,he,ProjectedCensusFV2Quadratic.char_two_add two]
  refine ⟨extend_outside two hc _ _ ha, ?_⟩
  change Outside x⁻¹ ∧ x + x⁻¹ = _
  rw [hx]
  refine ⟨extend_outside two hc _ _ ha, ?_⟩
  apply toPair_injective
  change ProjectedCensusFV2Quadratic.qadd (0,a) (a,a) = (a,0)
  simp [ProjectedCensusFV2Quadratic.qadd,ProjectedCensusFV2Quadratic.char_two_add two]

end ProjectedCensusFV2Reciprocal

#print axioms ProjectedCensusFV2Reciprocal.Outside
#print axioms ProjectedCensusFV2Reciprocal.nonzero
#print axioms ProjectedCensusFV2Reciprocal.artin_sum
#print axioms ProjectedCensusFV2Reciprocal.reciprocal_exists
#print axioms ProjectedCensusFV2Reciprocal.initial
#print axioms ProjectedCensusFV2Reciprocal.initial_spec
#print axioms ProjectedCensusFV2Reciprocal.outside_square
#print axioms ProjectedCensusFV2Reciprocal.extend_outside
#print axioms ProjectedCensusFV2Reciprocal.embed
#print axioms ProjectedCensusFV2Reciprocal.next_spec
