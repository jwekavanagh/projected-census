import Research.Combinatorics.ProjectedCensusFV2RollingMultiplication

set_option autoImplicit false

namespace ProjectedCensusFV2MultiplicationMachine

open ProjectedCensusFV2SequentialStorage
open ProjectedCensusFV2AdditionMachine (xorBit)
open ProjectedCensusFV2ShiftMachine (andBit)

/-- Finite control states for in-place multiplication. -/
inductive Phase where
  | select
  | accumulate
  | rewindInput
  | shift
  | rewindOutput
  | advance
  | halt
  deriving Repr, DecidableEq

/-- Four binary tapes and finite control.
    No unbounded arithmetic counter occurs in the state. -/
structure State where
  multiplicand : Tape
  multiplier : Tape
  modulus : Tape
  accumulator : Tape
  coefficient : Bool
  high : Bool
  prior : Bool
  phase : Phase
  deriving Repr, DecidableEq

def initialState
    (xs ys zs : List Bool) : State :=
  ⟨load xs, load ys, load zs,
    load (List.replicate xs.length false),
    false, false, false, .select⟩

/-- Generalized initialization for an arbitrary
    accumulator, used by the round invariant. -/
def roundState
    (xs ys zs as : List Bool) : State :=
  ⟨load xs, load ys, load zs, load as,
    false, false, false, .select⟩

def storage (s : State) : Nat :=
  cells s.multiplicand +
  cells s.multiplier +
  cells s.modulus +
  cells s.accumulator

/-- One local transition.

    Each branch examines only finite control, current
    tape symbols, or tape boundary markers.

    Each transition performs a bounded number of
    local reads, writes, and head movements. -/
def tick (s : State) : State :=
  match s.phase with
  | .select =>
    match read s.multiplier with
    | none =>
      { s with phase := .halt }
    | some c =>
      { s with
        coefficient := c
        high := false
        prior := false
        phase := .accumulate }
  | .accumulate =>
    match read s.multiplicand, read s.accumulator with
    | some x, some a =>
      { s with
        multiplicand := moveRight s.multiplicand
        accumulator := moveRight
          (write (xorBit a (andBit s.coefficient x))
            s.accumulator)
        high := x }
    | _, _ =>
      { s with phase := .rewindInput }
  | .rewindInput =>
    match s.multiplicand.left with
    | [] =>
      { s with prior := false, phase := .shift }
    | _ :: _ =>
      { s with
        multiplicand := moveLeft s.multiplicand
        accumulator := moveLeft s.accumulator }
  | .shift =>
    match read s.multiplicand, read s.modulus with
    | some x, some z =>
      { s with
        multiplicand := moveRight
          (write (xorBit s.prior (andBit s.high z))
            s.multiplicand)
        modulus := moveRight s.modulus
        prior := x }
    | _, _ =>
      { s with phase := .rewindOutput }
  | .rewindOutput =>
    match s.multiplicand.left with
    | [] =>
      { s with phase := .advance }
    | _ :: _ =>
      { s with
        multiplicand := moveLeft s.multiplicand
        modulus := moveLeft s.modulus }
  | .advance =>
    { s with
      multiplier := moveRight s.multiplier
      phase := .select }
  | .halt => s

/-- Fuel is external to the machine state.
    It is an execution and proof parameter. -/
def execute : Nat → State → State
  | 0, s => s
  | n + 1, s => execute n (tick s)

def executionTrace : Nat → State → List State
  | 0, s => [s]
  | n + 1, s => s :: executionTrace n (tick s)

def transitionCount (n : Nat) (s : State) : Nat :=
  (executionTrace n s).length - 1

/-- Candidate round horizon.
    Correctness of this horizon is a later obligation. -/
def roundFuel (b : Nat) : Nat :=
  4 * b + 6

def multiplicationFuel (b : Nat) : Nat :=
  b * roundFuel b + 1

def finish (xs ys zs : List Bool) : State :=
  execute (multiplicationFuel xs.length)
    (initialState xs ys zs)

def operationalMultiply
    (xs ys zs : List Bool) : List Bool :=
  contents (finish xs ys zs).accumulator

theorem initialState_storage
    (xs ys zs : List Bool) :
    storage (initialState xs ys zs) =
      xs.length + ys.length + zs.length + xs.length := by
  simp [storage, initialState, load_cells]

theorem initialState_storage_equal
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : zs.length = xs.length) :
    storage (initialState xs ys zs) =
      4 * xs.length := by
  rw [initialState_storage, hy, hz]
  omega

theorem roundState_storage
    (xs ys zs as : List Bool) :
    storage (roundState xs ys zs as) =
      xs.length + ys.length + zs.length + as.length := by
  simp [storage, roundState, load_cells]

/-- Every local transition preserves each tape's
    allocated binary cell count. -/
theorem tick_tape_cells (s : State) :
    cells (tick s).multiplicand =
      cells s.multiplicand ∧
    cells (tick s).multiplier =
      cells s.multiplier ∧
    cells (tick s).modulus =
      cells s.modulus ∧
    cells (tick s).accumulator =
      cells s.accumulator := by
  unfold tick
  split <;>
    repeat' first
      | split
      | simp_all only [
          moveRight_cells,
          moveLeft_cells,
          write_cells,
          and_self
        ]
      | rfl

theorem tick_storage (s : State) :
    storage (tick s) = storage s := by
  obtain ⟨hx, hy, hz, ha⟩ := tick_tape_cells s
  unfold storage
  rw [hx, hy, hz, ha]

theorem execute_zero (s : State) :
    execute 0 s = s := by
  rfl

theorem execute_succ (n : Nat) (s : State) :
    execute (n + 1) s = execute n (tick s) := by
  rfl

theorem execute_add (m n : Nat) (s : State) :
    execute (m + n) s =
      execute n (execute m s) := by
  induction m generalizing s with
  | zero =>
    simp [execute]
  | succ m ih =>
    rw [Nat.succ_add]
    simp only [execute]
    exact ih (tick s)

theorem execute_storage (n : Nat) (s : State) :
    storage (execute n s) = storage s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute_succ, ih, tick_storage]

theorem trace_length (n : Nat) (s : State) :
    (executionTrace n s).length = n + 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [executionTrace, List.length_cons, ih]

theorem trace_storage
    (n : Nat) (s t : State)
    (ht : t ∈ executionTrace n s) :
    storage t = storage s := by
  induction n generalizing s with
  | zero =>
    have he : t = s := by
      simpa [executionTrace] using ht
    subst t
    rfl
  | succ n ih =>
    simp only [executionTrace, List.mem_cons] at ht
    rcases ht with ht | ht
    · subst t
      rfl
    · exact (ih (tick s) ht).trans (tick_storage s)

theorem transitionCount_exact (n : Nat) (s : State) :
    transitionCount n s = n := by
  simp [transitionCount, trace_length]

theorem tick_halted (s : State)
    (h : s.phase = .halt) :
    tick s = s := by
  simp [tick, h]

theorem execute_halted
    (n : Nat) (s : State)
    (h : s.phase = .halt) :
    execute n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [execute_succ, tick_halted s h, ih]

theorem tick_select_empty
    (s : State)
    (hp : s.phase = .select)
    (hy : read s.multiplier = none) :
    tick s = { s with phase := .halt } := by
  simp [tick, hp, hy]

theorem tick_select_bit
    (s : State) (c : Bool)
    (hp : s.phase = .select)
    (hy : read s.multiplier = some c) :
    tick s =
      { s with
        coefficient := c
        high := false
        prior := false
        phase := .accumulate } := by
  simp [tick, hp, hy]

theorem tick_accumulate_bit
    (s : State) (x a : Bool)
    (hp : s.phase = .accumulate)
    (hx : read s.multiplicand = some x)
    (ha : read s.accumulator = some a) :
    tick s =
      { s with
        multiplicand := moveRight s.multiplicand
        accumulator := moveRight
          (write (xorBit a (andBit s.coefficient x))
            s.accumulator)
        high := x } := by
  simp [tick, hp, hx, ha]

theorem tick_shift_bit
    (s : State) (x z : Bool)
    (hp : s.phase = .shift)
    (hx : read s.multiplicand = some x)
    (hz : read s.modulus = some z) :
    tick s =
      { s with
        multiplicand := moveRight
          (write (xorBit s.prior (andBit s.high z))
            s.multiplicand)
        modulus := moveRight s.modulus
        prior := x } := by
  simp [tick, hp, hx, hz]

theorem tick_advance (s : State)
    (hp : s.phase = .advance) :
    tick s =
      { s with
        multiplier := moveRight s.multiplier
        phase := .select } := by
  simp [tick, hp]

theorem tick_multiplier_unchanged
    (s : State) (hp : s.phase ≠ .advance) :
    (tick s).multiplier = s.multiplier := by
  unfold tick
  split <;>
    repeat' first
      | split
      | rfl
      | contradiction

theorem tick_modulus_contents (s : State) :
    contents (tick s).modulus =
      contents s.modulus := by
  unfold tick
  split <;>
    repeat' first
      | split
      | rfl
      | simp only [moveRight_contents, moveLeft_contents]

theorem execute_modulus_contents
    (n : Nat) (s : State) :
    contents (execute n s).modulus =
      contents s.modulus := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute_succ, ih, tick_modulus_contents]

theorem tick_multiplier_contents (s : State) :
    contents (tick s).multiplier =
      contents s.multiplier := by
  unfold tick
  split <;>
    repeat' first
      | split
      | rfl
      | simp only [moveRight_contents]

theorem execute_multiplier_contents
    (n : Nat) (s : State) :
    contents (execute n s).multiplier =
      contents s.multiplier := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute_succ, ih, tick_multiplier_contents]

theorem multiplicationFuel_eq (b : Nat) :
    multiplicationFuel b = 4 * b^2 + 6 * b + 1 := by
  unfold multiplicationFuel roundFuel
  ring

theorem multiplicationFuel_quadratic
    (b : Nat) (hb : 1 ≤ b) :
    multiplicationFuel b ≤ 11 * b^2 := by
  rw [multiplicationFuel_eq]
  have h : b ≤ b * b := by
    simpa using Nat.mul_le_mul_left b hb
  nlinarith

theorem full_trace_storage
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : zs.length = xs.length)
    (t : State)
    (ht : t ∈ executionTrace
      (multiplicationFuel xs.length)
      (initialState xs ys zs)) :
    storage t = 4 * xs.length := by
  rw [trace_storage _ _ _ ht,
    initialState_storage_equal xs ys zs hy hz]

theorem finish_storage
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : zs.length = xs.length) :
    storage (finish xs ys zs) =
      4 * xs.length := by
  unfold finish
  rw [execute_storage,
    initialState_storage_equal xs ys zs hy hz]

theorem finish_modulus_contents
    (xs ys zs : List Bool) :
    contents (finish xs ys zs).modulus = zs := by
  unfold finish
  rw [execute_modulus_contents]
  exact load_contents zs

theorem finish_multiplier_contents
    (xs ys zs : List Bool) :
    contents (finish xs ys zs).multiplier = ys := by
  unfold finish
  rw [execute_multiplier_contents]
  exact load_contents ys

/-- Fixed-storage execution contract.

    The transition count refers to the specified
    execution horizon, not a proved first-halt time.

    Arithmetic correctness and termination are
    deliberately not asserted here. -/
theorem execution_horizon_storage_contract
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : zs.length = xs.length) :
    transitionCount
      (multiplicationFuel xs.length)
      (initialState xs ys zs) =
        4 * xs.length^2 + 6 * xs.length + 1 ∧
    (∀ t ∈ executionTrace
      (multiplicationFuel xs.length)
      (initialState xs ys zs),
        storage t = 4 * xs.length) ∧
    contents (finish xs ys zs).modulus = zs ∧
    contents (finish xs ys zs).multiplier = ys := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [transitionCount_exact, multiplicationFuel_eq]
  · intro t ht
    exact full_trace_storage xs ys zs hy hz t ht
  · exact finish_modulus_contents xs ys zs
  · exact finish_multiplier_contents xs ys zs

end ProjectedCensusFV2MultiplicationMachine

#print axioms ProjectedCensusFV2MultiplicationMachine.Phase
#print axioms ProjectedCensusFV2MultiplicationMachine.State
#print axioms ProjectedCensusFV2MultiplicationMachine.initialState
#print axioms ProjectedCensusFV2MultiplicationMachine.roundState
#print axioms ProjectedCensusFV2MultiplicationMachine.storage
#print axioms ProjectedCensusFV2MultiplicationMachine.tick
#print axioms ProjectedCensusFV2MultiplicationMachine.execute
#print axioms ProjectedCensusFV2MultiplicationMachine.executionTrace
#print axioms ProjectedCensusFV2MultiplicationMachine.transitionCount
#print axioms ProjectedCensusFV2MultiplicationMachine.roundFuel
#print axioms ProjectedCensusFV2MultiplicationMachine.multiplicationFuel
#print axioms ProjectedCensusFV2MultiplicationMachine.finish
#print axioms ProjectedCensusFV2MultiplicationMachine.operationalMultiply
#print axioms ProjectedCensusFV2MultiplicationMachine.initialState_storage
#print axioms ProjectedCensusFV2MultiplicationMachine.initialState_storage_equal
#print axioms ProjectedCensusFV2MultiplicationMachine.roundState_storage
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_tape_cells
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_storage
#print axioms ProjectedCensusFV2MultiplicationMachine.execute_zero
#print axioms ProjectedCensusFV2MultiplicationMachine.execute_succ
#print axioms ProjectedCensusFV2MultiplicationMachine.execute_add
#print axioms ProjectedCensusFV2MultiplicationMachine.execute_storage
#print axioms ProjectedCensusFV2MultiplicationMachine.trace_length
#print axioms ProjectedCensusFV2MultiplicationMachine.trace_storage
#print axioms ProjectedCensusFV2MultiplicationMachine.transitionCount_exact
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_halted
#print axioms ProjectedCensusFV2MultiplicationMachine.execute_halted
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_select_empty
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_select_bit
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_accumulate_bit
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_shift_bit
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_advance
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_multiplier_unchanged
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_modulus_contents
#print axioms ProjectedCensusFV2MultiplicationMachine.execute_modulus_contents
#print axioms ProjectedCensusFV2MultiplicationMachine.tick_multiplier_contents
#print axioms ProjectedCensusFV2MultiplicationMachine.execute_multiplier_contents
#print axioms ProjectedCensusFV2MultiplicationMachine.multiplicationFuel_eq
#print axioms ProjectedCensusFV2MultiplicationMachine.multiplicationFuel_quadratic
#print axioms ProjectedCensusFV2MultiplicationMachine.full_trace_storage
#print axioms ProjectedCensusFV2MultiplicationMachine.finish_storage
#print axioms ProjectedCensusFV2MultiplicationMachine.finish_modulus_contents
#print axioms ProjectedCensusFV2MultiplicationMachine.finish_multiplier_contents
#print axioms ProjectedCensusFV2MultiplicationMachine.execution_horizon_storage_contract
