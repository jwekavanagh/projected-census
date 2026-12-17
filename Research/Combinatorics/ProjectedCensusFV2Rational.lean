module
public import Research.Combinatorics.ProjectedCensusFV2Hash
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Research.Combinatorics.ProjectedCensusFV2Generator
public import Mathlib.Algebra.Polynomial.Degree.Domain
public import Mathlib.Algebra.Polynomial.Monic

@[expose] public section
namespace ProjectedCensusFV2Rational

open Polynomial ProjectedCensusFV2Generator ProjectedCensusFV2Reciprocal
open ProjectedCensusFV2QuadraticField ProjectedCensusFV2RecursiveField

variable {F K L : Type} [Field F] [Field K] [Field L]

noncomputable def pair (F : Type) [Field F] : Nat → F[X] × F[X]
  | 0 => (X,1)
  | n+1 =>
    let p := pair F n
    (p.1 ^ 2 + p.2 ^ 2, p.1 * p.2)

noncomputable def modulus (a : F) (n : Nat) :=
  (pair F n).1 - C a * (pair F n).2

theorem degree (F : Type) [Field F] (n : Nat) :
    (pair F n).1.Monic ∧ (pair F n).1.natDegree = 2^n ∧
      (pair F n).2.natDegree < 2^n := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    obtain ⟨mon,eq,lt⟩ := ih
    let u := (pair F n).1
    let v := (pair F n).2
    have du : (u^2).natDegree = 2^(n+1) := by
      rw [natDegree_pow, pow_succ', show u.natDegree = _ from eq]
    have dv : (v^2).natDegree < (u^2).natDegree := by
      rw [natDegree_pow,du,pow_succ']
      exact Nat.mul_lt_mul_of_pos_left lt (by decide)
    exact ⟨(mon.pow 2).add_of_left (degree_lt_degree dv),
      (natDegree_add_eq_left_of_natDegree_lt dv).trans du,
      natDegree_mul_le.trans_lt (by rw [pow_succ]; change u.natDegree + v.natDegree < _
                                    change u.natDegree = _ at eq
                                    change v.natDegree < _ at lt
                                    omega)⟩

theorem modulus_spec (a : F) (n : Nat) :
    (modulus a n).Monic ∧ (modulus a n).natDegree = 2^n := by
  obtain ⟨mon,eq,lt⟩ := degree F n
  have cmp : (C a * (pair F n).2).natDegree < (pair F n).1.natDegree :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (lt_of_lt_of_eq lt eq.symm)
  exact ⟨mon.sub_of_left (degree_lt_degree cmp),
    (natDegree_sub_eq_left_of_natDegree_lt cmp).trans eq⟩

theorem scaling (φ : F[X] →+* K) (ι : K →+* L) (x : L) (nz : x ≠ 0)
    (eq : x + x⁻¹ = ι (φ X)) (n : Nat) :
    let ψ := lift φ ι x
    ψ (pair F (n+1)).1 = x^(2^n) * ι (φ (pair F n).1) ∧
    ψ (pair F (n+1)).2 = x^(2^n) * ι (φ (pair F n).2) := by
  induction n with
  | zero =>
    simp only [pair,map_add,map_pow,map_mul,map_one,lift_X,← eq,pow_zero,pow_one]
    rw [mul_add,mul_inv_cancel₀ nz,pow_two]
    simp
  | succ n ih =>
    obtain ⟨ha,hb⟩ := ih
    simp only [pair] at ha hb ⊢
    simp only [map_add,map_pow,map_mul,ha,hb] at *
    constructor <;> rw [pow_succ (2 : Nat) n, pow_mul] <;> ring

theorem lift_zero (φ : F[X] →+* K) (ι : K →+* L) (x : L) (nz : x ≠ 0)
    (eq : x + x⁻¹ = ι (φ X)) (n : Nat) (a : F) (h : φ (modulus a n) = 0) :
    lift φ ι x (modulus a (n+1)) = 0 := by
  obtain ⟨ha,hb⟩ := scaling φ ι x nz eq n
  rw [modulus,map_sub,map_mul,sub_eq_zero] at h
  rw [modulus,map_sub,map_mul,lift_C,ha,hb,h,map_mul]
  ring

theorem generated [Fintype F] (two : (1 : F) + 1 = 0) (a : F)
    (ha : Outside a) (hi : Outside a⁻¹) (n : Nat) :
    ∃ K : Type, ∃ _field : Field K, ∃ _finite : Fintype K,
      ∃ φ : F[X] →+* K, Function.Surjective φ ∧ φ (modulus a n) = 0 ∧
        Fintype.card K = Fintype.card F ^ (2^n) ∧
        (1 : K) + 1 = 0 ∧ Outside (φ X) ∧ Outside (φ X)⁻¹ := by
  induction n with
  | zero =>
    refine ⟨F,inferInstance,inferInstance,evalRingHom a,?_,?_,by simp,two,?_,?_⟩
    · exact fun y => ⟨C y,by simp⟩
    · simp [modulus,pair]
    · simpa using ha
    · simpa using hi
  | succ n ih =>
    obtain ⟨K,field,finite,φ,sur,hz,size,t,hx,hy⟩ := ih
    let c := (φ X)⁻¹ ^ 2
    let hc := outside_square t hy
    let _ : Field (Extension c) := extensionField t c hc
    let x := ofPair (a := c) (0,φ X)
    obtain ⟨ox,oi,eq⟩ := next_spec t (φ X) hx hy
    refine ⟨Extension c,inferInstance,inferInstance,lift φ (embed t hc) x,
      lift_surjective φ sur t hx hy,lift_zero φ _ x (nonzero ox) eq n a hz,?_,
      field_characteristic_two t c hc,?_,?_⟩
    · rw [extension_cardinality,size,pow_succ (2:Nat) n,pow_mul]
    · rw [lift_X]; exact ox
    · rw [lift_X]; exact oi

open ProjectedCensusFV2Hash

theorem degree_lower [Fintype F] [Fintype K] (φ : F[X] →+* K)
    (sur : Function.Surjective φ) (p : F[X]) (pos : 0 < p.natDegree) (hz : φ p = 0) :
    Fintype.card K ≤ Fintype.card F ^ p.natDegree := by
  classical
  let f := fun x : Fin p.natDegree → F => φ (poly x)
  have onto : Function.Surjective f := by
    intro y
    obtain ⟨r,rfl⟩ := sur y
    have lt := natDegree_mod_lt r pos.ne'
    let x := fun i : Fin p.natDegree => (r % p).coeff i.val
    have eq : poly x = r % p := by
      ext i
      by_cases hi : i < p.natDegree
      · exact read_poly x ⟨i,hi⟩
      · have hd : (poly x).natDegree ≤ p.natDegree-1 :=
          natDegree_sum_le_of_forall_le _ _ fun j _ =>
            (natDegree_monomial_le _).trans (by omega)
        rw [coeff_eq_zero_of_natDegree_lt (show (poly x).natDegree < i by omega),
          coeff_eq_zero_of_natDegree_lt (show (r % p).natDegree < i by omega)]
    refine ⟨x,?_⟩
    unfold f
    rw [eq]
    have h := congrArg φ (EuclideanDomain.mod_add_div r p)
    simpa only [map_add,map_mul,hz,zero_mul,add_zero] using h
  simpa using Fintype.card_le_of_surjective f onto

theorem irreducible [Fintype F] (two : (1 : F) + 1 = 0) (a : F)
    (ha : Outside a) (hi : Outside a⁻¹) (n : Nat) : Irreducible (modulus a n) := by
  obtain ⟨K,field,finite,φ,sur,hz,size,_⟩ := generated two a ha hi n
  obtain ⟨mon,deg⟩ := modulus_spec a n
  refine ⟨not_isUnit_of_natDegree_pos _ (by rw [deg]; positivity),?_⟩
  intro p q eq
  by_contra! h
  have dp := natDegree_pos_of_not_isUnit_of_dvd_monic mon h.1 (dvd_of_mul_right_eq q eq.symm)
  have dq := natDegree_pos_of_not_isUnit_of_dvd_monic mon h.2 (dvd_of_mul_left_eq p eq.symm)
  have nz : p*q ≠ 0 := eq ▸ mon.ne_zero
  obtain ⟨np,nq⟩ := mul_ne_zero_iff.mp nz
  rw [eq,natDegree_mul np nq] at deg
  rw [eq,map_mul] at hz
  have lo (r : F[X]) (hr : 0 < r.natDegree) (zero : φ r = 0) : 2^n ≤ r.natDegree := by
    have l := degree_lower φ sur r hr zero
    rw [size] at l
    exact (Nat.pow_le_pow_iff_right Fintype.one_lt_card).mp l
  rcases mul_eq_zero.mp hz with z|z
  · have := lo p dp z; omega
  · have := lo q dq z; omega

end ProjectedCensusFV2Rational

#print axioms ProjectedCensusFV2Rational.pair
#print axioms ProjectedCensusFV2Rational.modulus
#print axioms ProjectedCensusFV2Rational.degree
#print axioms ProjectedCensusFV2Rational.modulus_spec
#print axioms ProjectedCensusFV2Rational.scaling
#print axioms ProjectedCensusFV2Rational.lift_zero
#print axioms ProjectedCensusFV2Rational.generated
#print axioms ProjectedCensusFV2Rational.degree_lower
#print axioms ProjectedCensusFV2Rational.irreducible
