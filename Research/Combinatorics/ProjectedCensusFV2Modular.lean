module
public import Research.Combinatorics.ProjectedCensusFV2Array

@[expose] public section
namespace ProjectedCensusFV2Modular

open Polynomial ProjectedCensusFV2Array
variable {F : Type} [Field F] {s : Nat} {E : F[X]} {e : Nat → F}

def reduce (s : Nat) (e : Nat → F) : Nat → (Nat → F) → Nat → F
  | 0, f => f
  | n+1, f =>
    let a := f (s+n)
    reduce s e n (store (s+n-1) fun i =>
      f i - a * (if n ≤ i then e (i-n) else 0))

theorem reduce_spec (pos : 0 < s) (mon : E.Monic) (deg : E.natDegree = s)
    (he : Represents e E) (n : Nat) {p : F[X]} {f : Nat → F}
    (hp : p.natDegree < s+n) (hf : Represents f p) :
    Represents (reduce s e n f) (p %ₘ E) := by
  induction n generalizing f p with
  | zero =>
    rw [reduce,(modByMonic_eq_self_iff mon).mpr (degree_lt_degree (by omega))]
    exact hf
  | succ n ih =>
    let r := p - C (f (s+n)) * (E * X^n)
    have bound : r.natDegree ≤ s+n := by
      unfold r
      apply (natDegree_sub_le _ _).trans
      exact max_le (by omega) ((natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans (by rw [deg,natDegree_X_pow])))
    have top : r.coeff (s+n) = 0 := by
      have hm : E.coeff s = 1 := deg ▸ mon.coeff_natDegree
      unfold r
      rw [coeff_sub,coeff_C_mul,coeff_mul_X_pow,hm,mul_one,hf,sub_self]
    have small : r.natDegree < s+n := by
      by_contra! h
      have eq := le_antisymm bound h
      rw [← eq] at top
      have z : r = 0 := leadingCoeff_eq_zero.mp top
      rw [z,natDegree_zero] at h
      omega
    have same : p %ₘ E = r %ₘ E := by
      apply modByMonic_eq_of_dvd_sub mon
      unfold r
      rw [sub_sub_cancel]
      exact dvd_mul_of_dvd_right (dvd_mul_right E _) _
    rw [same,reduce]
    apply ih small
    apply stored _ (show r.natDegree ≤ s+n-1 by omega)
    intro i
    unfold r
    unfold Represents at hf he
    simp only [coeff_sub,coeff_C_mul,coeff_mul_X_pow',hf,he]

def square (s : Nat) (e f : Nat → F) :=
  reduce s e s (store (2*s-1) (product f f))

theorem square_spec (pos : 0 < s) (mon : E.Monic) (deg : E.natDegree = s)
    (he : Represents e E) {p : F[X]} {f : Nat → F}
    (hp : p.natDegree < s) (hf : Represents f p) :
    Represents (square s e f) (p^2 %ₘ E) := by
  have lt : (p*p).natDegree < s+s := natDegree_mul_le.trans_lt (by omega)
  rw [sq]
  exact reduce_spec pos mon deg he s lt (stored _ (by omega) (product_spec hf hf))

def iterate (s : Nat) (e f : Nat → F) : Nat → Nat → F
  | 0 => f
  | n+1 => square s e (iterate s e f n)

theorem iterate_spec (pos : 0 < s) (mon : E.Monic) (deg : E.natDegree = s)
    (he : Represents e E) {p : F[X]} {f : Nat → F}
    (hp : p.natDegree < s) (hf : Represents f p) (n : Nat) :
    Represents (iterate s e f n) (p^(2^n) %ₘ E) := by
  induction n with
  | zero =>
    rw [iterate,pow_zero,pow_one,(modByMonic_eq_self_iff mon).mpr (degree_lt_degree (by omega))]
    exact hf
  | succ n ih =>
    have sm := natDegree_modByMonic_lt (p^(2^n)) mon (by
      intro h
      rw [h,natDegree_one] at deg
      omega)
    rw [iterate,pow_succ,pow_mul,sq,mul_modByMonic,← sq]
    exact square_spec pos mon deg he (by omega) ih

def evaluate (s : Nat) (f : Nat → F) (x : F) :=
  ∑ i ∈ Finset.range s, f i * x^i

theorem evaluate_spec {p : F[X]} {f : Nat → F} (hp : p.natDegree < s)
    (hf : Represents f p) (x : F) : evaluate s f x = p.eval x := by
  unfold Represents at hf
  simp only [evaluate,eval_eq_sum_range' hp,hf]

end ProjectedCensusFV2Modular

#print axioms ProjectedCensusFV2Modular.reduce
#print axioms ProjectedCensusFV2Modular.reduce_spec
#print axioms ProjectedCensusFV2Modular.square
#print axioms ProjectedCensusFV2Modular.square_spec
#print axioms ProjectedCensusFV2Modular.iterate
#print axioms ProjectedCensusFV2Modular.iterate_spec
#print axioms ProjectedCensusFV2Modular.evaluate
#print axioms ProjectedCensusFV2Modular.evaluate_spec
