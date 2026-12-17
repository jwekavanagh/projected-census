module
public import Research.Combinatorics.ProjectedCensusFV2Reciprocal
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.Monomial

@[expose] public section
namespace ProjectedCensusFV2Generator

open Polynomial ProjectedCensusFV2Reciprocal ProjectedCensusFV2QuadraticField
open ProjectedCensusFV2RecursiveField

variable {F K L : Type} [Field F] [Field K] [Field L]

theorem inv_represented [Finite L] (ψ : F[X] →+* L) (nz : ψ X ≠ 0) :
    ∃ p, ψ p = (ψ X)⁻¹ := by
  let A := Set.range ψ
  let f : A → A := fun y => ⟨ψ X * y.val, by
    obtain ⟨p,hp⟩ := y.property
    exact ⟨X*p, by rw [map_mul,hp]⟩⟩
  have inj : Function.Injective f := by
    intro y z h
    exact Subtype.ext (mul_left_cancel₀ nz (congrArg Subtype.val h))
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective inj ⟨1,1,map_one ψ⟩
  obtain ⟨p,hp⟩ := y.property
  have eq : ψ X * y.val = 1 := congrArg Subtype.val hy
  exact ⟨p,hp.trans (inv_eq_of_mul_eq_one_right eq).symm⟩

noncomputable def lift (φ : F[X] →+* K) (ι : K →+* L) (x : L) : F[X] →+* L :=
  eval₂RingHom ((ι.comp φ).comp C) x

theorem lift_X (φ : F[X] →+* K) (ι : K →+* L) (x : L) :
    lift φ ι x X = x := by simp [lift]

theorem lift_C (φ : F[X] →+* K) (ι : K →+* L) (x : L) (t : F) :
    lift φ ι x (C t) = ι (φ (C t)) := by simp [lift]

theorem recover [Finite L] (φ : F[X] →+* K) (sur : Function.Surjective φ)
    (ι : K →+* L) (x : L) (nz : x ≠ 0) (eq : x + x⁻¹ = ι (φ X)) (y : K) :
    ∃ p, lift φ ι x p = ι y := by
  obtain ⟨q,hq⟩ := inv_represented (lift φ ι x) (by rwa [lift_X])
  have h : (lift φ ι x).comp (compRingHom (X+q)) = ι.comp φ := by
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply,coe_compRingHom_apply,C_comp,lift_C]
    · rw [RingHom.comp_apply,coe_compRingHom_apply,X_comp,map_add,hq,lift_X,eq]
      rfl
  obtain ⟨p,rfl⟩ := sur y
  exact ⟨compRingHom (X+q) p, DFunLike.congr_fun h p⟩

theorem lift_surjective [Fintype K] (φ : F[X] →+* K) (sur : Function.Surjective φ)
    (two : (1 : K) + 1 = 0) (ha : Outside (φ X)) (hi : Outside (φ X)⁻¹) :
    let a := φ X
    let c := a⁻¹ ^ 2
    let hc := outside_square two hi
    letI := extensionField two c hc
    let x := ofPair (a := c) (0,a)
    Function.Surjective (lift φ (embed two hc) x) := by
  let a := φ X
  let c := a⁻¹ ^ 2
  let hc := outside_square two hi
  let _ := extensionField two c hc
  let x := ofPair (a := c) (0,a)
  have h := next_spec two a ha hi
  have base := recover φ sur (embed two hc) x (nonzero h.1) h.2.2
  change Function.Surjective (lift φ (embed two hc) x)
  intro y
  obtain ⟨p,hp⟩ := base y.re
  obtain ⟨q,hq⟩ := base (y.im / a)
  refine ⟨p+q*X,?_⟩
  rw [map_add,map_mul,hp,hq,lift_X]
  apply toPair_injective
  change ProjectedCensusFV2Quadratic.qadd (y.re,0)
    (ProjectedCensusFV2Quadratic.qmul c (y.im / a,0) (0,a)) = (y.re,y.im)
  simp [ProjectedCensusFV2Quadratic.qadd, ProjectedCensusFV2Quadratic.qmul,
    div_mul_cancel₀ _ (show a ≠ 0 from nonzero ha)]

end ProjectedCensusFV2Generator

#print axioms ProjectedCensusFV2Generator.inv_represented
#print axioms ProjectedCensusFV2Generator.lift
#print axioms ProjectedCensusFV2Generator.lift_X
#print axioms ProjectedCensusFV2Generator.lift_C
#print axioms ProjectedCensusFV2Generator.recover
#print axioms ProjectedCensusFV2Generator.lift_surjective
