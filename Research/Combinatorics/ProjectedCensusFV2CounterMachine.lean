import Research.Combinatorics.ProjectedCensusFV2BinaryEnumeration
import Research.Combinatorics.ProjectedCensusFV2SequentialStorage

set_option autoImplicit false

namespace ProjectedCensusFV2CounterMachine

open ProjectedCensusFV2BinaryEnumeration
open ProjectedCensusFV2SequentialStorage

/-- Three finite control phases. -/
inductive Phase where
  | scan
  | rewind
  | halt
  deriving Repr, DecidableEq

/-- One binary tape and a finite carry register. -/
structure State where
  tape : Tape
  carry : Bool
  phase : Phase
  deriving Repr, DecidableEq

def initialState (xs : List Bool) : State :=
  ⟨load xs, true, .scan⟩

/-- One local transition.

    During scan, the current digit is replaced by
    its sum with the carry, and the head moves right.

    During rewind, the head moves left without
    changing any digit.

    Boundary detection is a local end-marker test.
    Halt is absorbing. -/
def tick (s : State) : State :=
  match s.phase with
  | .halt => s
  | .scan =>
    match s.tape.right with
    | [] => { s with phase := .rewind }
    | x :: xs =>
      ⟨⟨(Bool.xor x s.carry) :: s.tape.left, xs⟩,
        x && s.carry, .scan⟩
  | .rewind =>
    match s.tape.left with
    | [] => { s with phase := .halt }
    | x :: xs =>
      ⟨⟨xs, x :: s.tape.right⟩,
        s.carry, .rewind⟩

def execute : Nat → State → State
  | 0, s => s
  | n + 1, s => execute n (tick s)

theorem execute_zero (s : State) :
    execute 0 s = s := by
  rfl

theorem execute_succ (n : Nat) (s : State) :
    execute (n + 1) s =
      execute n (tick s) := by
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

theorem tick_halted (s : State)
    (h : s.phase = .halt) :
    tick s = s := by
  simp [tick, h]

theorem execute_halted (n : Nat) (s : State)
    (h : s.phase = .halt) :
    execute n s = s := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [execute_succ, tick_halted s h, ih]

/-- Logical carry specification for an arbitrary
    incoming carry bit. -/
def carrySpec : Bool → List Bool → List Bool × Bool
  | c, [] => ([], c)
  | c, x :: xs =>
    let r := carrySpec (x && c) xs
    (Bool.xor x c :: r.1, r.2)

theorem carrySpec_false (xs : List Bool) :
    carrySpec false xs = (xs, false) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [carrySpec, ih, Bool.xor]

theorem carrySpec_true (xs : List Bool) :
    carrySpec true xs = increment xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | false =>
      simp [carrySpec, increment,
        carrySpec_false, Bool.xor]
    | true =>
      simp [carrySpec, increment, ih, Bool.xor]

theorem carrySpec_width (c : Bool) (xs : List Bool) :
    (carrySpec c xs).1.length = xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih =>
    simp [carrySpec, ih]

/-- After one transition per input digit, the head
    is at the right boundary and the modified digits
    are stored in the reversed left segment. -/
theorem execute_scan
    (l xs : List Bool) (c : Bool) :
    execute xs.length ⟨⟨l, xs⟩, c, .scan⟩ =
      ⟨⟨(carrySpec c xs).1.reverse ++ l, []⟩,
        (carrySpec c xs).2, .scan⟩ := by
  induction xs generalizing l c with
  | nil =>
    simp [execute, carrySpec]
  | cons x xs ih =>
    simp only [List.length_cons, execute_succ, tick]
    have h := ih (Bool.xor x c :: l) (x && c)
    simpa [carrySpec, List.reverse_cons,
      List.append_assoc] using h

theorem scan_boundary (l : List Bool) (c : Bool) :
    tick ⟨⟨l, []⟩, c, .scan⟩ =
      ⟨⟨l, []⟩, c, .rewind⟩ := by
  rfl

/-- Rewinding restores the left boundary without
    changing the logical tape contents. -/
theorem execute_rewind
    (l r : List Bool) (c : Bool) :
    execute l.length ⟨⟨l, r⟩, c, .rewind⟩ =
      ⟨⟨[], l.reverse ++ r⟩, c, .rewind⟩ := by
  induction l generalizing r with
  | nil =>
    simp [execute]
  | cons x xs ih =>
    simp only [List.length_cons, execute_succ, tick]
    simpa [List.reverse_cons, List.append_assoc]
      using ih (x :: r)

theorem rewind_boundary (r : List Bool) (c : Bool) :
    tick ⟨⟨[], r⟩, c, .rewind⟩ =
      ⟨⟨[], r⟩, c, .halt⟩ := by
  rfl

/-- A complete scan, a boundary transition,
    a complete rewind, and a final halt transition. -/
def counterFuel (b : Nat) : Nat :=
  2 * b + 2

theorem counterFuel_decomposition (b : Nat) :
    counterFuel b = (b + 1) + (b + 1) := by
  unfold counterFuel
  omega

theorem scan_loaded (xs : List Bool) :
    execute xs.length (initialState xs) =
      ⟨⟨(increment xs).1.reverse, []⟩,
        (increment xs).2, .scan⟩ := by
  simpa [initialState, load, carrySpec_true]
    using execute_scan [] xs true

theorem scan_complete (xs : List Bool) :
    execute (xs.length + 1) (initialState xs) =
      ⟨⟨(increment xs).1.reverse, []⟩,
        (increment xs).2, .rewind⟩ := by
  rw [execute_add, scan_loaded]
  rfl

theorem rewind_increment (xs : List Bool) :
    execute xs.length
      ⟨⟨(increment xs).1.reverse, []⟩,
        (increment xs).2, .rewind⟩ =
      ⟨⟨[], (increment xs).1⟩,
        (increment xs).2, .rewind⟩ := by
  have h := execute_rewind
    (increment xs).1.reverse [] (increment xs).2
  simpa [increment_width] using h

theorem counter_penultimate (xs : List Bool) :
    execute ((xs.length + 1) + xs.length)
      (initialState xs) =
        ⟨⟨[], (increment xs).1⟩,
          (increment xs).2, .rewind⟩ := by
  rw [execute_add, scan_complete, rewind_increment]

theorem counter_finish (xs : List Bool) :
    execute (counterFuel xs.length)
      (initialState xs) =
        ⟨load (increment xs).1,
          (increment xs).2, .halt⟩ := by
  have hf :
      counterFuel xs.length =
        ((xs.length + 1) + xs.length) + 1 := by
    unfold counterFuel
    omega
  rw [hf, execute_add, counter_penultimate]
  rfl

/-- The operational result is read from the final
    tape configuration and carry register. -/
def operationalIncrement (xs : List Bool) :
    List Bool × Bool :=
  let s := execute (counterFuel xs.length)
    (initialState xs)
  (contents s.tape, s.carry)

theorem operationalIncrement_correct (xs : List Bool) :
    operationalIncrement xs = increment xs := by
  unfold operationalIncrement
  rw [counter_finish]
  simp [load_contents]

theorem operationalIncrement_width (xs : List Bool) :
    (operationalIncrement xs).1.length =
      xs.length := by
  rw [operationalIncrement_correct, increment_width]

theorem operationalIncrement_value (xs : List Bool) :
    binaryValue (operationalIncrement xs).1 +
      (if (operationalIncrement xs).2
        then 2 ^ xs.length else 0) =
          binaryValue xs + 1 := by
  rw [operationalIncrement_correct]
  exact increment_value xs

theorem operationalIncrement_overflow (xs : List Bool) :
    (operationalIncrement xs).2 = true ↔
      binaryValue xs + 1 = 2 ^ xs.length := by
  rw [operationalIncrement_correct]
  exact increment_overflow_iff xs

theorem counter_head_restored (xs : List Bool) :
    position
      (execute (counterFuel xs.length)
        (initialState xs)).tape = 0 := by
  rw [counter_finish]
  exact load_position _

theorem counter_halted (xs : List Bool) :
    (execute (counterFuel xs.length)
      (initialState xs)).phase = .halt := by
  rw [counter_finish]

theorem halt_persists (s : State) (m n : Nat)
    (hm : m ≤ n)
    (hh : (execute m s).phase = .halt) :
    (execute n s).phase = .halt := by
  have he : n = m + (n - m) := by omega
  rw [he, execute_add, execute_halted _ _ hh]
  exact hh

theorem counter_no_early_halt (xs : List Bool)
    (n : Nat) (hn : n < counterFuel xs.length) :
    (execute n (initialState xs)).phase ≠ .halt := by
  intro hh
  have hm : n ≤ (xs.length + 1) + xs.length := by
    unfold counterFuel at hn
    omega
  have hp := halt_persists
    (initialState xs) n
    ((xs.length + 1) + xs.length) hm hh
  rw [counter_penultimate] at hp
  cases hp

theorem counter_halt_iff (xs : List Bool) (n : Nat) :
    (execute n (initialState xs)).phase = .halt ↔
      counterFuel xs.length ≤ n := by
  constructor
  · intro h
    by_contra hn
    exact counter_no_early_halt xs n (by omega) h
  · intro h
    exact halt_persists
      (initialState xs)
      (counterFuel xs.length)
      n h (counter_halted xs)

theorem tick_cells (s : State) :
    cells (tick s).tape = cells s.tape := by
  rcases s with ⟨⟨l, r⟩, c, p⟩
  cases p with
  | halt => rfl
  | scan =>
    cases r with
    | nil => rfl
    | cons x xs =>
      simp [tick, cells]
      omega
  | rewind =>
    cases l with
    | nil => rfl
    | cons x xs =>
      simp [tick, cells]
      omega

theorem execute_cells (n : Nat) (s : State) :
    cells (execute n s).tape = cells s.tape := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute_succ, ih, tick_cells]

/-- Proof trace; not retained by the operational
    implementation. -/
def executionTrace : Nat → State → List State
  | 0, s => [s]
  | n + 1, s => s :: executionTrace n (tick s)

theorem executionTrace_length (n : Nat) (s : State) :
    (executionTrace n s).length = n + 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [executionTrace, List.length_cons, ih]

theorem executionTrace_cells
    (n : Nat) (s t : State)
    (h : t ∈ executionTrace n s) :
    cells t.tape = cells s.tape := by
  induction n generalizing s with
  | zero =>
    have ht : t = s := by
      simpa [executionTrace] using h
    subst t
    rfl
  | succ n ih =>
    simp only [executionTrace, List.mem_cons] at h
    rcases h with h | h
    · subst t
      rfl
    · exact (ih (tick s) h).trans (tick_cells s)

def transitionCount (n : Nat) (s : State) : Nat :=
  (executionTrace n s).length - 1

theorem transitionCount_exact (n : Nat) (s : State) :
    transitionCount n s = n := by
  simp [transitionCount, executionTrace_length]

theorem counter_transitions (xs : List Bool) :
    transitionCount (counterFuel xs.length)
      (initialState xs) = 2 * xs.length + 2 := by
  rw [transitionCount_exact]
  rfl

theorem counter_storage (xs : List Bool)
    (n : Nat) (t : State)
    (h : t ∈ executionTrace n (initialState xs)) :
    cells t.tape = xs.length := by
  rw [executionTrace_cells n (initialState xs) t h]
  exact load_cells xs

theorem counter_state_storage (xs : List Bool)
    (n : Nat) :
    cells (execute n (initialState xs)).tape =
      xs.length := by
  rw [execute_cells]
  exact load_cells xs

/-- A complete operational increment on an already
    loaded fixed-width tape.

    Storage counts binary tape cells. The carry and
    phase require only constant finite control. -/
theorem counter_contract (xs : List Bool) :
    operationalIncrement xs = increment xs ∧
    (∀ n : Nat,
      (execute n (initialState xs)).phase = .halt ↔
        2 * xs.length + 2 ≤ n) ∧
    position
      (execute (counterFuel xs.length)
        (initialState xs)).tape = 0 ∧
    transitionCount (counterFuel xs.length)
      (initialState xs) = 2 * xs.length + 2 ∧
    (∀ n : Nat, ∀ t : State,
      t ∈ executionTrace n (initialState xs) →
        cells t.tape = xs.length) := by
  refine ⟨operationalIncrement_correct xs, ?_,
    counter_head_restored xs,
    counter_transitions xs, ?_⟩
  · intro n
    exact counter_halt_iff xs n
  · intro n t ht
    exact counter_storage xs n t ht

/-- Bridge to the verified canonical counter states. -/
theorem counterAt_operational_successor (b n : Nat) :
    (operationalIncrement (counterAt b n)).1 =
      counterAt b (n + 1) := by
  rw [operationalIncrement_correct]
  rfl

theorem counterAt_operational_last_overflow (b : Nat) :
    (operationalIncrement
      (counterAt b (2 ^ b - 1))).2 = true := by
  rw [operationalIncrement_correct]
  exact counterAt_last_overflow b

theorem counterAt_operational_no_early_overflow
    (b n : Nat) (h : n + 1 < 2 ^ b) :
    (operationalIncrement (counterAt b n)).2 =
      false := by
  rw [operationalIncrement_correct]
  exact counterAt_no_early_overflow b n h

theorem counterAt_operational_transitions (b n : Nat) :
    transitionCount (counterFuel b)
      (initialState (counterAt b n)) =
        2 * b + 2 := by
  rw [transitionCount_exact]
  rfl

theorem counterAt_operational_storage
    (b n k : Nat) (t : State)
    (h : t ∈ executionTrace k
      (initialState (counterAt b n))) :
    cells t.tape = b := by
  rw [counter_storage _ _ _ h, counterAt_width]

end ProjectedCensusFV2CounterMachine
