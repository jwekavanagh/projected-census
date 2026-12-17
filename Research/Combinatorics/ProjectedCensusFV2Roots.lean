module
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.RingDivision

@[expose] public section
namespace ProjectedCensusFV2Roots
open Polynomial
variable {F : Type} [Field F]

abbrev Bi (K : Type) [Field K] := Polynomial (Polynomial K)
noncomputable section

def face (P : Bi F) := P.map constantCoeff

def Child (P : Bi F) (c : F) (n : ℕ) (Q : Bi F) : Prop :=
  ∀ i, X^n * Q.coeff i = X^i * (taylor (C c) P).coeff i

theorem pivot (P : Bi F) (hp : face P ≠ 0) (c : F) :
    ((taylor (C c) P).coeff ((face P).rootMultiplicity c)).coeff 0 ≠ 0 := by
  let T := taylor c (face P)
  have h : T ≠ 0 := mt (taylor_eq_zero c _).mp hp
  have m : (face P).rootMultiplicity c = T.natTrailingDegree :=
    rootMultiplicity_eq_natTrailingDegree
  rw [m]
  have f : face (taylor (C c) P) = T := by simp [face,T]
  change constantCoeff _ ≠ 0
  unfold face at f
  rw [← coeff_map,f]
  exact trailingCoeff_ne_zero.mpr h

theorem child_degree (P : Bi F) (hp : face P ≠ 0) (c : F) (n : ℕ) (Q : Bi F)
    (eq : Child P c n Q) :
    n ≤ (face P).rootMultiplicity c ∧ (face Q).natDegree ≤ n := by
  constructor
  · by_contra! lt
    let j := (face P).rootMultiplicity c
    have e := congrArg (fun p : F[X] => p.coeff j) (eq j)
    simp only [coeff_X_pow_mul',ite_eq_right (show ¬ n ≤ j from Nat.not_le.mpr lt),
      le_refl,↓reduceIte,Nat.sub_self] at e
    exact pivot P hp c e.symm
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [face,coeff_map]
    change (Q.coeff i).coeff 0 = 0
    have e := congrArg (fun p : F[X] => p.coeff n) (eq i)
    simpa only [coeff_X_pow_mul',ite_eq_right (Nat.not_le.mpr hi),le_refl,↓reduceIte,
      Nat.sub_self] using e

theorem binary_budget (p : F[X]) :
    p.rootMultiplicity 0 + p.rootMultiplicity 1 ≤ p.natDegree := by
  classical
  rw [← count_roots,← count_roots]
  apply le_trans _ (card_roots' p)
  generalize p.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons x s ih =>
    by_cases h : x = 0
    · subst x; simp at *; omega
    by_cases k : x = 1
    · subst x; simp at *; omega
    simp [Ne.symm h,Ne.symm k]
    omega

theorem split_budget (P : Bi F) (hp : face P ≠ 0) (n m : ℕ) (Q R : Bi F)
    (left : Child P 0 n Q) (right : Child P 1 m R) :
    (face Q).natDegree + (face R).natDegree ≤ (face P).natDegree := by
  obtain ⟨a,b⟩ := child_degree P hp 0 n Q left
  obtain ⟨d,e⟩ := child_degree P hp 1 m R right
  exact (Nat.add_le_add (b.trans a) (e.trans d)).trans (binary_budget _)

def shift (P : Bi F) (c : F) : Bi F :=
  (taylor (C c) P).comp (C X * X)

theorem shift_coeff (P : Bi F) (c : F) (i : ℕ) :
    (shift P c).coeff i = X^i * (taylor (C c) P).coeff i := by
  unfold shift
  generalize taylor (C c) P = T
  induction T using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp,coeff_add,hp,hq,coeff_add,mul_add]
  | monomial j a =>
    rw [← C_mul_X_pow_eq_monomial,mul_comp,C_comp,pow_comp,X_comp,mul_pow,
      ← map_pow,← mul_assoc,← map_mul,C_mul_X_pow_eq_monomial,C_mul_X_pow_eq_monomial]
    by_cases h : j = i <;> simp [coeff_monomial,h,mul_comm]

theorem normalize (P : Bi F) (hp : P ≠ 0) :
    ∃ n : ℕ, ∃ Q : Bi F, P = C (X^n) * Q ∧ face Q ≠ 0 := by
  classical
  have ex : ∃ n, ∃ i, (P.coeff i).coeff n ≠ 0 := by
    by_contra! h
    exact hp (by ext i n; simp [h])
  let n := Nat.find ex
  have dvd : C (X^n) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [X_pow_dvd_iff]
    intro k hk
    by_contra bad
    exact (Nat.not_le.mpr hk) (Nat.find_min' ex ⟨i,bad⟩)
  obtain ⟨Q,eq⟩ := dvd
  refine ⟨n,Q,eq,?_⟩
  obtain ⟨i,hi⟩ := Nat.find_spec ex
  intro h
  apply hi
  change (P.coeff i).coeff n = 0
  rw [eq,coeff_C_mul,coeff_X_pow_mul',ite_eq_left le_rfl,Nat.sub_self]
  change constantCoeff _ = 0
  rw [← coeff_map]
  unfold face at h
  rw [h,coeff_zero]

theorem child_exists (P : Bi F) (hp : face P ≠ 0) (c : F) :
    ∃ n Q, Child P c n Q ∧ face Q ≠ 0 := by
  have ne : shift P c ≠ 0 := by
    intro h
    have e := shift_coeff P c ((face P).rootMultiplicity c)
    rw [h,coeff_zero] at e
    exact pivot P hp c (by rw [(mul_eq_zero.mp e.symm).resolve_left (by simp),coeff_zero])
  obtain ⟨n,Q,h,hq⟩ := normalize _ ne
  refine ⟨n,Q,?_,hq⟩
  intro i
  rw [← shift_coeff,h,coeff_C_mul]

theorem child_eval (P : Bi F) (c : F) (n : ℕ) (Q : Bi F) (h : Child P c n Q)
    (f : F[X]) : P.eval (X*f + C c) = 0 ↔ Q.eval f = 0 := by
  have eq : C (X^n) * Q = shift P c := by
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro i
    rw [coeff_C_mul,shift_coeff,h i]
  have e := congrArg (eval f) eq
  simp only [shift,eval_mul,eval_C,eval_comp,eval_X,taylor_eval] at e
  rw [← e,mul_eq_zero]
  simp

theorem forced_digit (P : Bi F) (c : F) (f : F[X]) (h : P.eval (X*f + C c) = 0) :
    (face P).eval c = 0 := by
  have e := congrArg (constantCoeff : F[X] →+* F) h
  rw [← eval_map_apply] at e
  simpa [face] using e

theorem norm_eval (P Q : Bi F) (n : ℕ) (eq : P = C (X^n) * Q) (f : F[X]) :
    P.eval f = 0 ↔ Q.eval f = 0 := by
  rw [eq,eval_mul,eval_C,mul_eq_zero]
  simp

theorem face_degree (P Q : Bi F) (n : ℕ) (eq : P = C (X^n) * Q) :
    (face Q).natDegree ≤ P.natDegree := by
  rw [eq,natDegree_C_mul (by simp)]
  exact natDegree_map_le

theorem child_y_degree (P : Bi F) (c : F) (n : ℕ) (Q : Bi F) (h : Child P c n Q) :
    Q.natDegree ≤ P.natDegree := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have e := h i
  have lt : (taylor (C c) P).natDegree < i := by rwa [natDegree_taylor]
  rw [coeff_eq_zero_of_natDegree_lt lt,mul_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (by simp)

end

end ProjectedCensusFV2Roots

#print axioms ProjectedCensusFV2Roots.face
#print axioms ProjectedCensusFV2Roots.Child
#print axioms ProjectedCensusFV2Roots.pivot
#print axioms ProjectedCensusFV2Roots.child_degree
#print axioms ProjectedCensusFV2Roots.binary_budget
#print axioms ProjectedCensusFV2Roots.split_budget
#print axioms ProjectedCensusFV2Roots.shift
#print axioms ProjectedCensusFV2Roots.shift_coeff
#print axioms ProjectedCensusFV2Roots.normalize
#print axioms ProjectedCensusFV2Roots.child_exists
#print axioms ProjectedCensusFV2Roots.child_eval
#print axioms ProjectedCensusFV2Roots.forced_digit
#print axioms ProjectedCensusFV2Roots.norm_eval
#print axioms ProjectedCensusFV2Roots.face_degree
#print axioms ProjectedCensusFV2Roots.child_y_degree
