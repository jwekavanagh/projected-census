module
public import Research.Combinatorics.ProjectedCensusFV2TupleClock

/-! Uniform clock for comparator executions plus tuple bit transfers
and the number of hash evaluations. A hash evaluation counts once here. -/
@[expose] public section
namespace ProjectedCensusFV2ComparatorCost
open ProjectedCensusFV2Envelope ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2DirectBounds
open ProjectedCensusFV2TupleClock ProjectedCensusFV2PrefixCost ProjectedCensusFV2Charges
open ProjectedCensusFV2Explicit ProjectedCensusFV2Projection ProjectedCensusFV8G

def base (A a B : ℕ) := exponent a A (lengthBound B)+1

theorem alphabet (s : Verifier) (d A a B l : ℕ)
    (hl : l ≤ A*bits (common B s)^a+1) :
    2^l ≤ clock a (base A a B) (encode s d).length := by
  have e := log_transfer _ _ _ (size_le s d B)
  have h := hl.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.pow_le_pow_left e a)) 1)
  have pos : 0 < bits (encode s d).length ^ a := Nat.pow_pos (by unfold bits; omega)
  unfold clock base exponent
  apply Nat.pow_le_pow_right (by decide)
  rw [mul_pow,← Nat.mul_assoc] at h
  rw [Nat.succ_mul]
  omega

def unitCost (A a B C n : ℕ) :=
  1 + 2*(tupleSize A a B).val n + perCall A a B C n

def localBound (A a B C : ℕ) : Bound :=
  1 + 2*tupleSize A a B + (2*(input+2))^(exponent 1 C (tupleSize A a B))

def rate (A a B C : ℕ) :=
  power ((64*input^3)*localBound A a B C) + base A a B*4 +
    (power (256*input^3) + base A a B*6) + 1

theorem times (a n x y : ℕ) : clock a x n * clock a y n = clock a (x+y) n := by
  rw [clock,clock,clock,Nat.add_mul,Nat.pow_add]

theorem product (a n u v t r : ℕ) (P : Bound) (ha : 1 ≤ a)
    (h : u ≤ P.val n) (hv : v ≤ clock a t n) :
    u*v^r ≤ clock a (power P + t*r) n := by
  rw [← times,show clock a (t*r) n = (clock a t n)^r by
    unfold clock; rw [← pow_mul]; congr 1; ring]
  exact Nat.mul_le_mul (h.trans (dyadic P n a ha)) (Nat.pow_le_pow_left hv _)

theorem budget (s : Verifier) (d A a B C l : ℕ) (hd : d ≤ s.n) (ha : 1 ≤ a)
    (hp : 1 ≤ l) (hl : l ≤ A*bits (common B s)^a+1)
    (f : Inputs → Coordinates l) :
    let z := counted s d l (parameters d l) f
    let n := (encode s d).length
    z.2.1*unitCost A a B C n + z.2.2 ≤ clock a (rate A a B C) n := by
  intro z n
  obtain ⟨_,hc,he⟩ := direct s d l hp f
  have hv := alphabet s d A a B l hl
  have hn : d ≤ n := hd.trans ((Nat.le_add_right _ _).trans (codec s d []).2.1)
  have hu : unitCost A a B C n ≤ (localBound A a B C).val n :=
    Nat.add_le_add le_rfl (clock_one _ _)
  apply le_trans _ (plus _ _ _ _)
  apply Nat.add_le_add
  · apply (Nat.mul_le_mul_right _ hc).trans
    rw [Nat.mul_right_comm]
    exact product _ _ _ _ _ _ (64*input^3*localBound A a B C) ha
      (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hn 3)) hu) hv
  · exact he.trans (product _ _ _ _ _ _ (256*input^3) ha
      (Nat.mul_le_mul_left 256 (Nat.pow_le_pow_left hn 3)) hv)

end ProjectedCensusFV2ComparatorCost

#print axioms ProjectedCensusFV2ComparatorCost.base
#print axioms ProjectedCensusFV2ComparatorCost.alphabet
#print axioms ProjectedCensusFV2ComparatorCost.unitCost
#print axioms ProjectedCensusFV2ComparatorCost.localBound
#print axioms ProjectedCensusFV2ComparatorCost.rate
#print axioms ProjectedCensusFV2ComparatorCost.times
#print axioms ProjectedCensusFV2ComparatorCost.product
#print axioms ProjectedCensusFV2ComparatorCost.budget
