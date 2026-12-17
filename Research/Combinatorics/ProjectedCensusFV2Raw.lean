module
public import Research.Combinatorics.ProjectedCensusFV2Reduction
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.CharP.Lemmas

@[expose] public section
namespace ProjectedCensusFV2Raw

open Polynomial ProjectedCensusFV2Reduction

variable {F : Type} [Field F]

noncomputable def raw (E : F[X]) (s : Nat) (t : F) (p : F[X]) (j : Fin 4) : F :=
  ((p ^ (s ^ j.val)) %ₘ E).eval t

theorem raw_add [CharP F 2] (E : F[X]) (h : E.Monic) (r : Nat) (t : F) (p q : F[X]) :
    raw E (2^r) t (p+q) = raw E (2^r) t p + raw E (2^r) t q := by
  funext j
  simp only [raw, Pi.add_apply, ← pow_mul]
  rw [add_pow_char_pow, ← AdjoinRoot.modByMonicHom_mk h, map_add, map_add,
    AdjoinRoot.modByMonicHom_mk, AdjoinRoot.modByMonicHom_mk, eval_add]

theorem raw_spread [Fintype F] [DecidableEq F]
    (s : Nat) (hs : 2 ≤ s) (q : Fintype.card F = 16*s^2)
    (E : F[X]) (h : E.Monic) (irr : Irreducible E) (degree : E.natDegree = s)
    (S : Finset F[X]) (large : s^4 ≤ S.card) (short : ∀ p ∈ S, p.natDegree < s) :
    ∃ t : F, s^3 ≤ (S.image (raw E s t)).card := by
  classical
  let _ : Fact (Irreducible E) := ⟨irr⟩
  let φ := AdjoinRoot.mk E
  let rep := AdjoinRoot.modByMonicHom h
  have left : Function.LeftInverse φ rep := AdjoinRoot.mk_leftInverse h
  have small (p : F[X]) (hp : p ∈ S) : rep (φ p) = p := by
    rw [show rep (φ p) = p %ₘ E from rfl]
    exact (modByMonic_eq_self_iff h).mpr (degree_lt_degree (by rw [degree]; exact short p hp))
  have inj : Set.InjOn φ S := by
    intro x hx y hy he
    exact (small x hx).symm.trans ((congrArg rep he).trans (small y hy))
  have big : s^4 ≤ (S.image φ).card := by rwa [Finset.card_image_of_injOn inj]
  let f := fun (x : AdjoinRoot E) (j : Fin 4) => rep (x ^ (s ^ j.val))
  have deg (x : AdjoinRoot E) (j : Fin 4) : (f x j).natDegree ≤ s-1 := by
    obtain ⟨p,hp⟩ := AdjoinRoot.mk_surjective (g := E) (x ^ (s ^ j.val))
    unfold f rep
    rw [← hp, AdjoinRoot.modByMonicHom_mk]
    have ht := natDegree_modByMonic_lt p h (fun e => irr.not_isUnit (e.symm ▸ isUnit_one))
    omega
  obtain ⟨t,ht⟩ := four_spread s hs q E (by omega) φ
    (fun _ e => AdjoinRoot.mk_eq_zero.mp e) _ big f (fun x _ => deg x)
    (fun x _ j => left _)
  refine ⟨t,?_⟩
  rw [Finset.image_image] at ht
  have eq : (fun x j => (f x j).eval t) ∘ φ = raw E s t := by
    funext p j
    simp only [Function.comp_apply, f, raw, ← map_pow]
    rfl
  rwa [eq] at ht

open ProjectedCensusFV2Hash

noncomputable def binary (F : Type) [Field F] {n : Nat} (x : Fin n → Bool) : F[X] :=
  poly fun i => if x i then 1 else 0

theorem binary_injective (F : Type) [Field F] (n : Nat) :
    Function.Injective (binary F (n := n)) := by
  intro x y he
  funext i
  have h := congrArg (fun p : F[X] => p.coeff i.val) he
  simp only [binary, read_poly] at h
  cases hx : x i <;> cases hy : y i <;> simp_all

theorem binary_add [CharP F 2] {n : Nat} (x y : Fin n → Bool) :
    binary F (fun i => x i != y i) = binary F x + binary F y := by
  have two : (1 : F) + 1 = 0 := by
    simpa only [Nat.cast_ofNat, one_add_one_eq_two] using (CharP.cast_eq_zero F 2)
  unfold binary poly
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← map_add]
  apply congrArg (monomial i.val)
  cases hx : x i <;> cases hy : y i <;> simp [hx,hy,two]

theorem binary_spread [Fintype F] [DecidableEq F]
    (s : Nat) (hs : 2 ≤ s) (q : Fintype.card F = 16*s^2)
    (E : F[X]) (h : E.Monic) (irr : Irreducible E) (degree : E.natDegree = s)
    {n : Nat} (hn : n ≤ s) (S : Finset (Fin n → Bool)) (large : s^4 ≤ S.card) :
    ∃ t : F, s^3 ≤ (S.image fun x => raw E s t (binary F x)).card := by
  classical
  have big : s^4 ≤ (S.image (binary F)).card := by
    rwa [Finset.card_image_of_injective _ (binary_injective F n)]
  have short : ∀ p ∈ S.image (binary F), p.natDegree < s := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hp
    apply lt_of_le_of_lt _ (show s-1 < s by omega)
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (by omega)
  obtain ⟨t,ht⟩ := raw_spread s hs q E h irr degree _ big short
  rw [Finset.image_image] at ht
  exact ⟨t,ht⟩

end ProjectedCensusFV2Raw

#print axioms ProjectedCensusFV2Raw.raw
#print axioms ProjectedCensusFV2Raw.raw_add
#print axioms ProjectedCensusFV2Raw.raw_spread
#print axioms ProjectedCensusFV2Raw.binary
#print axioms ProjectedCensusFV2Raw.binary_injective
#print axioms ProjectedCensusFV2Raw.binary_add
#print axioms ProjectedCensusFV2Raw.binary_spread
