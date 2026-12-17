module
public import Research.Combinatorics.ProjectedCensusFV2PrefixCost
public import Research.Combinatorics.ProjectedCensusFV2Oracle

/-! A comparator is a fixed transducer reading the explicit list codec.
The clock and output width apply even to tuples outside the promise. -/
@[expose] public section
namespace ProjectedCensusFV2TupleClock
open ProjectedCensusFV2Envelope ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2DirectBounds
open ProjectedCensusFV8G

variable {Q K : ℕ} (M : Table Q K)

def Costed (B : ℕ) :=
  ∀ xs : Inputs, Halted M (clock 1 B (serialize xs).length) (serialize xs) ∧
    (algorithm M 1 B (serialize xs)).length = xs.length

def comparator (B : ℕ) : Comparator := fun xs i =>
  ((algorithm M 1 B (serialize xs))[i.val]?).getD false

theorem output_eq (B : ℕ) (h : Costed M B) (xs : Inputs) :
    List.ofFn (comparator M B xs) = algorithm M 1 B (serialize xs) := by
  apply List.ext_getElem
  · simp [(h xs).2]
  · intro i hi hj
    simp [comparator,hj]

theorem entry_length (x : Word) : (entry x).length = 2*x.length+1 := by
  induction x with
  | nil => rfl
  | cons b bs ih => simp only [entry,List.length_cons,ih]; omega

theorem length_le (xs : Inputs) (H : ℕ) (h : ∀ x ∈ xs, x.length ≤ H) :
    (serialize xs).length ≤ xs.length*(2*H+2)+1 := by
  induction xs with
  | nil => simp [serialize]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    rw [serialize,List.length_cons,List.length_append,entry_length,List.length_cons,Nat.succ_mul xs.length]
    omega

def tupleSize (A a B : ℕ) : Bound :=
  let L := lengthBound B
  (num A * (L+2)^a + 1)*(2*L+2)+1

theorem size_le (s : Verifier) (d B : ℕ) :
    common B s ≤ (lengthBound B).val (encode s d).length := by
  let m := (encode s d).length
  have hs := (codec s d []).2.1
  have hn : s.n ≤ m := by unfold m; omega
  have hg : s.gs.length ≤ 4*m+1 := by unfold m; omega
  let u := m+(4*m+1)+2*m+3
  have le : s.n+s.gs.length+2*s.n+3 ≤ u := by unfold u; omega
  change B+4*envelope s+6 ≤ B+4*(u+2+(4*(4*m+1)+1+4*(2*m+3)+1)*(5+3*(u+2)))+6
  dsimp only [envelope]
  gcongr

theorem tuple_le (s : Verifier) (d A a B : ℕ) (xs : Inputs)
    (hk : xs.length ≤ A*bits (common B s)^a+1)
    (h : ∀ x ∈ xs, x.length ≤ common B s) :
    (serialize xs).length ≤ (tupleSize A a B).val (encode s d).length := by
  let L := (lengthBound B).val (encode s d).length
  have le : common B s ≤ L := size_le s d B
  have lg : bits (common B s) ≤ L+2 := by
    apply le_trans _ (Nat.add_le_add_right le 2)
    exact (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
  apply (length_le xs _ h).trans
  change _ ≤ (A*(L+2)^a+1)*(2*L+2)+1
  have l := hk.trans (Nat.add_le_add_right (Nat.mul_le_mul_left A (Nat.pow_le_pow_left lg a)) 1)
  gcongr

def perCall (A a B C n : ℕ) := clock 1 (exponent 1 C (tupleSize A a B)) n

theorem common_clock (s : Verifier) (d A a B C : ℕ) (hc : Costed M C) (xs : Inputs)
    (hk : xs.length ≤ A*bits (common B s)^a+1)
    (h : ∀ x ∈ xs, x.length ≤ common B s) :
    let t := perCall A a B C (encode s d).length
    Halted M t (serialize xs) ∧ result M t (serialize xs) = List.ofFn (comparator M C xs) := by
  rw [output_eq M C hc]
  exact stable M _ _ _ (hc xs).1 (clock_transfer 1 C _ _ _ (tuple_le s d A a B xs hk h))

end ProjectedCensusFV2TupleClock

#print axioms ProjectedCensusFV2TupleClock.Costed
#print axioms ProjectedCensusFV2TupleClock.comparator
#print axioms ProjectedCensusFV2TupleClock.output_eq
#print axioms ProjectedCensusFV2TupleClock.entry_length
#print axioms ProjectedCensusFV2TupleClock.length_le
#print axioms ProjectedCensusFV2TupleClock.tupleSize
#print axioms ProjectedCensusFV2TupleClock.size_le
#print axioms ProjectedCensusFV2TupleClock.tuple_le
#print axioms ProjectedCensusFV2TupleClock.perCall
#print axioms ProjectedCensusFV2TupleClock.common_clock
