import Research.Combinatorics.ProjectedCensusFV2MultiplicationCorrectness
import Research.Combinatorics.ProjectedCensusFV2RollingMultiplication

set_option autoImplicit false

namespace ProjectedCensusFV2OperationalMultiplication

open ProjectedCensusFV2Search
open ProjectedCensusFV2SequentialStorage
open ProjectedCensusFV2MultiplicationMachine
open ProjectedCensusFV2MultiplicationPasses
open ProjectedCensusFV2MultiplicationCorrectness
open ProjectedCensusFV2OperationalAddition
  (encodeBit decodeBit serialize deserialize
    serialize_length deserialize_serialize
    serialize_injective serialize_add)
open ProjectedCensusFV2OperationalShift
  (encodeBit_zero encodeBit_one
    operationalFieldShift
    operationalFieldShift_correct
    shiftSpec_serialized)
open ProjectedCensusFV2RollingMultiplication
open ProjectedCensusFV2ShiftCost
  (countedMul countedMul_value)
open ProjectedCensusFV2ShiftMachine
  (lastBit shiftSpec)
open ProjectedCensusFV2AdditionMachine
  (xorBit zipXor)

variable {b : Nat}

/-- Serialization exposes the first coefficient
    followed by the serialized remaining coefficients. -/
theorem serialize_cons {n : Nat}
    (y : Bits (n + 1)) :
    serialize y =
      encodeBit (y 0) ::
        serialize (fun j : Fin n => y j.succ) := by
  unfold serialize
  rw [List.ofFn_succ]

/-- The zero vector is the all-false tape. -/
theorem serialize_zero (b : Nat) :
    serialize (0 : Bits b) =
      List.replicate b false := by
  induction b with
  | zero =>
    simp [serialize]
  | succ b ih =>
    rw [serialize_cons]
    change
      encodeBit (0 : ZMod 2) ::
        serialize (0 : Bits b) =
        List.replicate (b + 1) false
    rw [encodeBit_zero, ih]
    rfl

/-- The list-level conditional accumulator agrees
    with the rolling arithmetic accumulator. -/
theorem accumulateSpec_serialized
    (a x : Bits b) (c : ZMod 2) :
    accumulateSpec (encodeBit c)
      (serialize x) (serialize a) =
      serialize (updateAccumulator a x c) := by
  have he :
      (serialize x).length =
        (serialize a).length := by
    simp [serialize_length]
  have hc : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by
    decide
  rcases hc c with h | h
  · subst c
    rw [encodeBit_zero, accumulateSpec_false _ _ he,
      updateAccumulator_zero]
  · subst c
    rw [encodeBit_one, accumulateSpec_true _ _ he,
      updateAccumulator_one]
    have hzip : ∀ (us vs : List Bool),
        List.zipWith xorBit us vs = zipXor us vs := by
      intro us
      induction us with
      | nil =>
        intro vs
        cases vs <;> rfl
      | cons u us ih =>
        intro vs
        cases vs with
        | nil => rfl
        | cons v vs =>
          simp [List.zipWith, zipXor, ih]
    rw [hzip]
    exact serialize_add a x

/-- The in-place shift specification agrees
    with the verified operational field shift. -/
theorem shiftSpec_rolling
    (z x : Bits b) :
    shiftSpec (serialize x) (serialize z) =
      serialize (operationalFieldShift z x) := by
  rw [operationalFieldShift_correct]
  exact shiftSpec_serialized z x

/-- Generalized correspondence for an arbitrary
    accumulator and an arbitrary multiplier width. -/
theorem multiplySpec_rolling
    (z : Bits b) (n : Nat)
    (x : Bits b) (y : Bits n) (a : Bits b) :
    multiplySpec (serialize z)
      (serialize y) (serialize x) (serialize a) =
      serialize (rollingMultiply z n x y a) := by
  induction n generalizing x a with
  | zero =>
    have hy : serialize y = [] := by
      apply List.length_eq_zero_iff.mp
      exact serialize_length y
    rw [hy, multiplySpec_nil, rollingMultiply_zero]
  | succ n ih =>
    rw [serialize_cons, multiplySpec_cons,
      accumulateSpec_serialized, shiftSpec_rolling,
      rollingMultiply_succ]
    exact ih
      (operationalFieldShift z x)
      (fun j => y j.succ)
      (updateAccumulator a x (y 0))

/-- Full machine multiplication agrees with the
    rolling arithmetic algorithm. -/
theorem operationalMultiply_rolling
    (z x y : Bits b) :
    operationalMultiply
      (serialize x) (serialize y) (serialize z) =
      serialize (rollingMul z x y) := by
  have hy :
      (serialize y).length =
        (serialize x).length := by
    simp [serialize_length]
  have hz :
      (serialize x).length =
        (serialize z).length := by
    simp [serialize_length]
  rw [operationalMultiply_correct _ _ _ hy hz]
  rw [serialize_length, ← serialize_zero b]
  unfold rollingMul
  exact multiplySpec_rolling z b x y 0

/-- Canonical finite-field multiplication bridge. -/
theorem operationalMultiply_serialized
    (z x y : Bits b) :
    operationalMultiply
      (serialize x) (serialize y) (serialize z) =
      serialize (ProjectedCensusFV2Shift.mul z x y) := by
  rw [operationalMultiply_rolling, rollingMul_correct]

/-- Correspondence with the counted arithmetic
    operation used by the existing resource proofs. -/
theorem operationalMultiply_counted
    (z x y : Bits b) :
    operationalMultiply
      (serialize x) (serialize y) (serialize z) =
      serialize (countedMul z x y).1 := by
  rw [operationalMultiply_serialized, countedMul_value]

theorem operationalMultiply_serialized_width
    (z x y : Bits b) :
    (operationalMultiply
      (serialize x) (serialize y) (serialize z)).length =
        b := by
  rw [operationalMultiply_serialized, serialize_length]

/-- Decode the verified multiplication output. -/
def operationalFieldMultiply
    (z x y : Bits b) : Bits b :=
  deserialize
    (operationalMultiply
      (serialize x) (serialize y) (serialize z))
    (operationalMultiply_serialized_width z x y)

theorem operationalFieldMultiply_correct
    (z x y : Bits b) :
    operationalFieldMultiply z x y =
      ProjectedCensusFV2Shift.mul z x y := by
  unfold operationalFieldMultiply
  have h := operationalMultiply_serialized z x y
  have transport :
      forall (xs ys : List Bool)
        (hx : xs.length = b)
        (hy : ys.length = b),
        xs = ys ->
        deserialize xs hx = deserialize ys hy := by
    intro xs ys hx hy he
    subst ys
    rfl
  exact
    (transport _ _ _ _ h).trans
      (deserialize_serialize
        (ProjectedCensusFV2Shift.mul z x y))

theorem operationalFieldMultiply_counted
    (z x y : Bits b) :
    operationalFieldMultiply z x y =
      (countedMul z x y).1 := by
  rw [operationalFieldMultiply_correct, countedMul_value]

/- ==================================================
   Exact first-halt timing
   ================================================== -/

/-- After processing all remaining multiplier bits,
    but before the final empty-selection transition,
    the machine is still in the select phase. -/
theorem execute_rounds_select
    (zs ys xs as processed : List Bool)
    (c h p : Bool)
    (hz : xs.length = zs.length)
    (ha : xs.length = as.length) :
    (execute (ys.length * roundFuel xs.length)
      (boundary xs ys zs as processed c h p)).phase =
        .select := by
  induction ys generalizing xs as processed c h p with
  | nil =>
    simp [execute_zero, boundary]
  | cons bit ys ih =>
    have hf :
        (bit :: ys).length * roundFuel xs.length =
          roundFuel xs.length +
            ys.length * roundFuel xs.length := by
      simp only [List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega
    rw [hf, execute_add]
    rw [execute_round xs ys zs as processed
      bit c h p hz ha]
    have hs := shiftSpec_width xs zs hz
    have hac := accumulateSpec_length bit xs as ha
    have hr := ih
      (shiftSpec xs zs)
      (accumulateSpec bit xs as)
      (bit :: processed)
      bit
      (lastBit xs false)
      (lastBit xs false)
      (hs.trans hz)
      (hs.trans hac.symm)
    rw [hs] at hr
    exact hr

/-- Halting is absorbing under any later execution. -/
theorem halt_persists
    (s : State) (m n : Nat)
    (hm : m ≤ n)
    (hh : (execute m s).phase = .halt) :
    (execute n s).phase = .halt := by
  have he : n = m + (n - m) := by
    omega
  rw [he, execute_add]
  rw [execute_halted _ _ hh]
  exact hh

/-- A nonhalt state at a later time excludes
    halting at every earlier time. -/
theorem nonhalt_before
    (s : State) (m n : Nat)
    (hm : m ≤ n)
    (hn : (execute n s).phase ≠ .halt) :
    (execute m s).phase ≠ .halt := by
  intro hh
  exact hn (halt_persists s m n hm hh)

/-- The final round boundary is nonhalting. -/
theorem penultimate_select
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length) :
    (execute (xs.length * roundFuel xs.length)
      (initialState xs ys zs)).phase = .select := by
  have ha :
      xs.length =
        (List.replicate xs.length false).length := by
    simp
  have hr := execute_rounds_select
    zs ys xs (List.replicate xs.length false)
    [] false false false hz ha
  rw [hy] at hr
  simpa only [initial_boundary] using hr

/-- Every transition strictly before the scheduled
    horizon occurs before the first halt. -/
theorem no_early_halt
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length)
    (n : Nat)
    (hn : n < multiplicationFuel xs.length) :
    (execute n (initialState xs ys zs)).phase ≠
      .halt := by
  have hm :
      n ≤ xs.length * roundFuel xs.length := by
    unfold multiplicationFuel at hn
    omega
  apply nonhalt_before
    (initialState xs ys zs)
    n
    (xs.length * roundFuel xs.length)
    hm
  rw [penultimate_select xs ys zs hy hz]
  decide

/-- The scheduled horizon is exactly the first
    halting time of the initialized machine. -/
theorem first_halt_exact
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length) :
    (execute (multiplicationFuel xs.length)
      (initialState xs ys zs)).phase = .halt ∧
    (∀ n : Nat,
      n < multiplicationFuel xs.length →
      (execute n (initialState xs ys zs)).phase ≠
        .halt) := by
  constructor
  · exact finish_halted xs ys zs hy hz
  · intro n hn
    exact no_early_halt xs ys zs hy hz n hn

theorem halt_iff_horizon
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length)
    (n : Nat) :
    (execute n (initialState xs ys zs)).phase =
      .halt ↔
      multiplicationFuel xs.length ≤ n := by
  constructor
  · intro hh
    by_contra h
    have hn : n < multiplicationFuel xs.length := by
      omega
    exact no_early_halt xs ys zs hy hz n hn hh
  · intro hn
    exact halt_persists
      (initialState xs ys zs)
      (multiplicationFuel xs.length)
      n hn
      (first_halt_exact xs ys zs hy hz).1

/- ==================================================
   Combined canonical operational contract
   ================================================== -/

theorem operationalFieldMultiply_first_halt
    (z x y : Bits b) (n : Nat) :
    (execute n
      (initialState
        (serialize x) (serialize y) (serialize z))).phase =
          .halt ↔
        4 * b^2 + 6 * b + 1 ≤ n := by
  have hy :
      (serialize y).length =
        (serialize x).length := by
    simp [serialize_length]
  have hz :
      (serialize x).length =
        (serialize z).length := by
    simp [serialize_length]
  rw [halt_iff_horizon _ _ _ hy hz,
    serialize_length, multiplicationFuel_eq]

theorem operationalFieldMultiply_transitions
    (z x y : Bits b) :
    transitionCount
      (multiplicationFuel b)
      (initialState
        (serialize x) (serialize y) (serialize z)) =
          4 * b^2 + 6 * b + 1 := by
  rw [transitionCount_exact, multiplicationFuel_eq]

theorem operationalFieldMultiply_storage
    (z x y : Bits b) (t : State)
    (ht : t ∈ executionTrace
      (multiplicationFuel b)
      (initialState
        (serialize x) (serialize y) (serialize z))) :
    storage t = 4 * b := by
  have hy :
      (serialize y).length =
        (serialize x).length := by
    simp [serialize_length]
  have hz :
      (serialize z).length =
        (serialize x).length := by
    simp [serialize_length]
  have ht' :
      t ∈ executionTrace
        (multiplicationFuel (serialize x).length)
        (initialState
          (serialize x) (serialize y) (serialize z)) := by
    simpa only [serialize_length] using ht
  have hs := scheduled_storage
    (serialize x) (serialize y) (serialize z)
    hy hz t ht'
  simpa only [serialize_length] using hs

theorem operationalFieldMultiply_quadratic
    (z x y : Bits b) (hb : 1 ≤ b) :
    transitionCount
      (multiplicationFuel b)
      (initialState
        (serialize x) (serialize y) (serialize z)) ≤
          11 * b^2 := by
  rw [transitionCount_exact]
  exact multiplicationFuel_quadratic b hb

/-- Canonical arithmetic correctness, exact first
    halting time, and allocated binary tape storage.

    Initialization, extraction, and simulation on
    another machine model remain separate costs. -/
theorem operationalFieldMultiply_contract
    (z x y : Bits b) :
    operationalFieldMultiply z x y =
      (countedMul z x y).1 ∧
    (∀ n : Nat,
      (execute n
        (initialState
          (serialize x)
          (serialize y)
          (serialize z))).phase = .halt ↔
        4 * b^2 + 6 * b + 1 ≤ n) ∧
    transitionCount
      (multiplicationFuel b)
      (initialState
        (serialize x) (serialize y) (serialize z)) =
          4 * b^2 + 6 * b + 1 ∧
    (∀ t : State,
      t ∈ executionTrace
        (multiplicationFuel b)
        (initialState
          (serialize x)
          (serialize y)
          (serialize z)) →
      storage t = 4 * b) := by
  exact ⟨
    operationalFieldMultiply_counted z x y,
    operationalFieldMultiply_first_halt z x y,
    operationalFieldMultiply_transitions z x y,
    operationalFieldMultiply_storage z x y
  ⟩

end ProjectedCensusFV2OperationalMultiplication
