import Research.Combinatorics.ProjectedCensusFV2OperationalMultiplication
import Research.Combinatorics.ProjectedCensusFV2SearchCost

set_option autoImplicit false

namespace ProjectedCensusFV2BinaryEnumeration

open ProjectedCensusFV2Search
open ProjectedCensusFV2OperationalAddition
open ProjectedCensusFV2OperationalMultiplication
  (serialize_cons serialize_zero)
open ProjectedCensusFV2OperationalShift
  (encodeBit_zero encodeBit_one)
open ProjectedCensusFV2SearchCost
  (countedVectors countedVectors_value)

/-- Numerical value of a little-endian binary list. -/
def binaryValue : List Bool → Nat
  | [] => 0
  | c :: cs =>
    (if c then 1 else 0) + 2 * binaryValue cs

theorem binaryValue_bound (xs : List Bool) :
    binaryValue xs < 2 ^ xs.length := by
  induction xs with
  | nil =>
    simp [binaryValue]
  | cons c cs ih =>
    cases c <;>
      simp only [binaryValue, List.length_cons,
        Bool.false_eq_true, ite_false, ite_true,
        pow_succ] <;> omega

theorem binaryValue_zero (b : Nat) :
    binaryValue (List.replicate b false) = 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp [List.replicate_succ, binaryValue, ih]

/-- Fixed-width increment, returning the new digits
    and the overflow carry. -/
def increment : List Bool → List Bool × Bool
  | [] => ([], true)
  | false :: cs => (true :: cs, false)
  | true :: cs =>
    let r := increment cs
    (false :: r.1, r.2)

theorem increment_width (xs : List Bool) :
    (increment xs).1.length = xs.length := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases c <;> simp [increment, ih]

/-- The returned carry accounts for exactly one
    wraparound of the fixed-width counter. -/
theorem increment_value (xs : List Bool) :
    binaryValue (increment xs).1 +
      (if (increment xs).2 then 2 ^ xs.length else 0) =
        binaryValue xs + 1 := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | false =>
      simp [increment, binaryValue]
      omega
    | true =>
      cases h : (increment cs).2 <;>
        simp [increment, binaryValue,
          pow_succ, h] at ih ⊢ <;> omega

theorem increment_overflow_iff (xs : List Bool) :
    (increment xs).2 = true ↔
      binaryValue xs + 1 = 2 ^ xs.length := by
  have hv := increment_value xs
  have hb := binaryValue_bound (increment xs).1
  have hx := binaryValue_bound xs
  rw [increment_width] at hb
  cases h : (increment xs).2 with
  | false =>
    simp [h] at hv ⊢
    omega
  | true =>
    simp [h] at hv ⊢
    omega

theorem increment_no_overflow (xs : List Bool)
    (h : binaryValue xs + 1 < 2 ^ xs.length) :
    (increment xs).2 = false := by
  cases he : (increment xs).2 with
  | false => rfl
  | true =>
    have hh := (increment_overflow_iff xs).mp he
    omega

theorem increment_successor (xs : List Bool)
    (h : binaryValue xs + 1 < 2 ^ xs.length) :
    binaryValue (increment xs).1 =
      binaryValue xs + 1 := by
  have hv := increment_value xs
  rw [increment_no_overflow xs h] at hv
  simpa using hv

theorem increment_wraps (xs : List Bool)
    (h : (increment xs).2 = true) :
    binaryValue (increment xs).1 = 0 := by
  have hv := increment_value xs
  have hh := (increment_overflow_iff xs).mp h
  rw [h] at hv
  simp only [ite_true] at hv
  omega

/-- Logical number of inspected digit positions,
    including the empty-list overflow check.

    This is not yet a physical transition count. -/
def incrementVisits : List Bool → Nat
  | [] => 1
  | false :: _ => 1
  | true :: cs => 1 + incrementVisits cs

theorem incrementVisits_positive (xs : List Bool) :
    1 ≤ incrementVisits xs := by
  induction xs with
  | nil => decide
  | cons c cs ih =>
    cases c <;> simp [incrementVisits]

theorem incrementVisits_bound (xs : List Bool) :
    incrementVisits xs ≤ xs.length + 1 := by
  induction xs with
  | nil => decide
  | cons c cs ih =>
    cases c <;> simp [incrementVisits] <;> omega

/-- Canonical big-endian enumeration of Boolean lists.

    This list is a specification, not a proposed
    runtime allocation. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | b + 1 =>
    let ws := words b
    ws.map (List.cons false) ++
      ws.map (List.cons true)

theorem words_length (b : Nat) :
    (words b).length = 2 ^ b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    simp [words, ih, pow_succ, Nat.mul_two]

theorem words_width (b : Nat) (xs : List Bool)
    (h : xs ∈ words b) :
    xs.length = b := by
  induction b generalizing xs with
  | zero =>
    simp [words] at h
    subst xs
    rfl
  | succ b ih =>
    simp only [words, List.mem_append,
      List.mem_map] at h
    rcases h with h | h
    · obtain ⟨ys, hy, rfl⟩ := h
      simp [ih ys hy]
    · obtain ⟨ys, hy, rfl⟩ := h
      simp [ih ys hy]

theorem words_full (xs : List Bool) :
    xs ∈ words xs.length := by
  induction xs with
  | nil =>
    simp [words]
  | cons c cs ih =>
    cases c with
    | false =>
      simp only [List.length_cons, words,
        List.mem_append, List.mem_map]
      exact Or.inl ⟨cs, ih, rfl⟩
    | true =>
      simp only [List.length_cons, words,
        List.mem_append, List.mem_map]
      exact Or.inr ⟨cs, ih, rfl⟩

/-- The serialized canonical enumeration uses
    precisely the same big-endian order. -/
theorem serialize_vectors (b : Nat) :
    (vectors b).map (fun x => serialize x) =
      words b := by
  induction b with
  | zero =>
    simp [vectors, words, serialize]
  | succ b ih =>
    have hzero : ∀ x : Bits b,
        serialize (Fin.cons (0 : ZMod 2) x) =
          false :: serialize x := by
      intro x
      rw [serialize_cons]
      simp [encodeBit_zero]
    have hone : ∀ x : Bits b,
        serialize (Fin.cons (1 : ZMod 2) x) =
          true :: serialize x := by
      intro x
      rw [serialize_cons]
      simp [encodeBit_one]
    simp only [vectors, words, List.map_append,
      List.map_map, Function.comp_def]
    simp only [hzero, hone]
    rw [← ih]
    simp only [List.map_map, Function.comp_def]

theorem serialize_countedVectors (b : Nat) :
    (countedVectors b).1.map
      (fun x => serialize x) =
        words b := by
  rw [countedVectors_value, serialize_vectors]

/-- Numerical interpretation of canonical big-endian
    serialization. -/
def bigValue (xs : List Bool) : Nat :=
  binaryValue xs.reverse

theorem bigValue_cons (c : Bool) (xs : List Bool) :
    bigValue (c :: xs) =
      (if c then 2 ^ xs.length else 0) +
        bigValue xs := by
  have append_bit : ∀ (ys : List Bool) (d : Bool),
      binaryValue (ys ++ [d]) =
        binaryValue ys +
          (if d then 2 ^ ys.length else 0) := by
    intro ys
    induction ys with
    | nil =>
      intro d
      cases d <;> rfl
    | cons e ys ih =>
      intro d
      cases e <;> cases d <;>
        simp [binaryValue, ih, pow_succ] <;> omega
  unfold bigValue
  rw [List.reverse_cons, append_bit]
  simp only [List.length_reverse]
  omega

/-- Enumerated words have consecutive numerical
    values in canonical order. -/
theorem words_values (b : Nat) :
    (words b).map bigValue =
      List.range (2 ^ b) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    have hl :
        (words b).map
          (fun xs => bigValue (false :: xs)) =
            List.range (2 ^ b) := by
      simpa only [bigValue_cons, Bool.false_eq_true,
        ite_false, zero_add] using ih
    have hr :
        (words b).map
          (fun xs => bigValue (true :: xs)) =
            (List.range (2 ^ b)).map
              (fun n => 2 ^ b + n) := by
      rw [← ih, List.map_map]
      apply List.map_congr_left
      intro xs hx
      rw [bigValue_cons, words_width b xs hx]
      rfl
    simp only [words, List.map_append, List.map_map,
      Function.comp_def]
    rw [hl, hr, pow_succ]
    have he : 2 ^ b * 2 = 2 ^ b + 2 ^ b := by
      omega
    rw [he, List.range_add]

/-- One counter state, obtained after a specified
    number of fixed-width increments. -/
def counterAt (b : Nat) : Nat → List Bool
  | 0 => List.replicate b false
  | n + 1 => (increment (counterAt b n)).1

theorem counterAt_width (b n : Nat) :
    (counterAt b n).length = b := by
  induction n with
  | zero =>
    simp [counterAt]
  | succ n ih =>
    rw [counterAt, increment_width, ih]

theorem counterAt_value (b n : Nat)
    (hn : n < 2 ^ b) :
    binaryValue (counterAt b n) = n := by
  induction n with
  | zero =>
    exact binaryValue_zero b
  | succ n ih =>
    have hn' : n < 2 ^ b := by omega
    have hv := ih hn'
    have hh :
        binaryValue (counterAt b n) + 1 <
          2 ^ (counterAt b n).length := by
      rw [hv, counterAt_width]
      exact hn
    rw [counterAt, increment_successor _ hh, hv]

theorem counterAt_last_overflow (b : Nat) :
    (increment (counterAt b (2 ^ b - 1))).2 =
      true := by
  have hp : 0 < 2 ^ b := by positivity
  have hn : 2 ^ b - 1 < 2 ^ b := by omega
  apply (increment_overflow_iff _).mpr
  rw [counterAt_value b _ hn, counterAt_width]
  omega

theorem counterAt_no_early_overflow (b n : Nat)
    (hn : n + 1 < 2 ^ b) :
    (increment (counterAt b n)).2 = false := by
  apply increment_no_overflow
  rw [counterAt_value b n (by omega),
    counterAt_width]
  exact hn

/-- Reverse the little-endian counter state to obtain
    a canonical serialized candidate. -/
def counterWord (b n : Nat) : List Bool :=
  (counterAt b n).reverse

theorem counterWord_width (b n : Nat) :
    (counterWord b n).length = b := by
  simp [counterWord, counterAt_width]

theorem counterWord_value (b n : Nat)
    (hn : n < 2 ^ b) :
    bigValue (counterWord b n) = n := by
  simp [bigValue, counterWord, counterAt_value b n hn]

theorem counterWord_mem (b n : Nat) :
    counterWord b n ∈ words b := by
  have h := words_full (counterWord b n)
  rw [counterWord_width] at h
  exact h

/-- Fixed-width binary values uniquely identify
    their digit lists. -/
theorem binaryValue_injective_width
    (xs ys : List Bool)
    (hw : xs.length = ys.length)
    (hv : binaryValue xs = binaryValue ys) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys => simp at hw
  | cons x xs ih =>
    cases ys with
    | nil => simp at hw
    | cons y ys =>
      have hw' : xs.length = ys.length := by
        simpa using hw
      cases x <;> cases y <;>
        simp only [binaryValue, Bool.false_eq_true,
          ite_false, ite_true] at hv
      all_goals
        first
        | omega
        | have htail :
              binaryValue xs = binaryValue ys := by omega
          rw [ih ys hw' htail]

theorem bigValue_injective_width
    (xs ys : List Bool)
    (hw : xs.length = ys.length)
    (hv : bigValue xs = bigValue ys) :
    xs = ys := by
  have hr : xs.reverse = ys.reverse := by
    apply binaryValue_injective_width
    · simpa using hw
    · exact hv
  have h := congrArg List.reverse hr
  simpa using h

/-- The counter produces the canonical word at
    every valid enumeration index. -/
theorem counterWord_index (b n : Nat)
    (hn : n < 2 ^ b) :
    counterWord b n =
      (words b)[n]'(by rw [words_length]; exact hn) := by
  have hi : n < (words b).length := by
    rw [words_length]
    exact hn
  have hm : (words b)[n]'hi ∈ words b :=
    List.getElem_mem hi
  apply bigValue_injective_width
  · rw [counterWord_width, words_width b _ hm]
  · rw [counterWord_value b n hn]
    have h := congrArg
      (fun xs : List Nat => xs[n]?)
      (words_values b)
    simpa [List.getElem?_eq_getElem, hi, hn] using h.symm

/-- The counter-generated enumeration equals the
    canonical Boolean-list specification.

    This list equality is a proof specification;
    streaming execution need not allocate the list. -/
theorem counter_enumeration (b : Nat) :
    (List.range (2 ^ b)).map (counterWord b) =
      words b := by
  apply List.ext_getElem
  · simp [words_length]
  · intro n hl hr
    have hn : n < 2 ^ b := by
      simpa [words_length] using hr
    simpa [hn] using counterWord_index b n hn

theorem counter_canonical_enumeration (b : Nat) :
    (List.range (2 ^ b)).map (counterWord b) =
      (vectors b).map (fun x => serialize x) := by
  rw [serialize_vectors, counter_enumeration]

theorem counter_counted_enumeration (b : Nat) :
    (List.range (2 ^ b)).map (counterWord b) =
      (countedVectors b).1.map
        (fun x => serialize x) := by
  rw [countedVectors_value,
    counter_canonical_enumeration]

/-- Recover the canonical field-coordinate vector
    associated with a counter state. -/
def counterVector (b n : Nat) : Bits b :=
  deserialize (counterWord b n)
    (counterWord_width b n)

theorem counterVector_serialized (b n : Nat) :
    serialize (counterVector b n) =
      counterWord b n := by
  exact serialize_deserialize _ _

theorem counterVector_index (b n : Nat)
    (hn : n < 2 ^ b) :
    counterVector b n =
      (vectors b)[n]'(by rw [vectors_length]; exact hn) := by
  apply serialize_injective b
  rw [counterVector_serialized]
  have h := congrArg
    (fun xs : List (List Bool) => xs[n]?)
    (serialize_vectors b)
  have hv : n < (vectors b).length := by
    rw [vectors_length]
    exact hn
  have hw : n < (words b).length := by
    rw [words_length]
    exact hn
  have he :
      serialize ((vectors b)[n]'hv) =
        (words b)[n]'hw := by
    simpa [List.getElem?_eq_getElem, hv, hw] using h
  rw [he]
  exact counterWord_index b n hn

theorem counterVector_enumeration (b : Nat) :
    (List.range (2 ^ b)).map (counterVector b) =
      vectors b := by
  apply List.ext_getElem
  · simp [vectors_length]
  · intro n hl hr
    have hn : n < 2 ^ b := by
      simpa [vectors_length] using hr
    simpa [hn] using counterVector_index b n hn

/-- Combined mathematical enumeration contract.

    Digit visits are logical charges, not physical
    machine transitions or peak runtime storage. -/
theorem binaryEnumeration_contract (b : Nat) :
    (List.range (2 ^ b)).map (counterVector b) =
      vectors b ∧
    (∀ n : Nat,
      (counterAt b n).length = b) ∧
    (∀ n : Nat,
      n < 2 ^ b →
      binaryValue (counterAt b n) = n) ∧
    (∀ n : Nat,
      n + 1 < 2 ^ b →
      (increment (counterAt b n)).2 = false) ∧
    (increment (counterAt b (2 ^ b - 1))).2 = true ∧
    (∀ n : Nat,
      incrementVisits (counterAt b n) ≤ b + 1) := by
  refine ⟨counterVector_enumeration b,
    counterAt_width b,
    counterAt_value b,
    counterAt_no_early_overflow b,
    counterAt_last_overflow b, ?_⟩
  intro n
  have h := incrementVisits_bound (counterAt b n)
  rwa [counterAt_width] at h

end ProjectedCensusFV2BinaryEnumeration
