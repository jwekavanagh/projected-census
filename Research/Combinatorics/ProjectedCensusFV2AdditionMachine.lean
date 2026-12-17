import Research.Combinatorics.ProjectedCensusFV2SequentialStorage

set_option autoImplicit false

namespace ProjectedCensusFV2AdditionMachine

open ProjectedCensusFV2SequentialStorage

/-- Finite Boolean control for binary addition. -/
def xorBit : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

theorem xor_false_false :
    xorBit false false = false := by
  rfl

theorem xor_false_true :
    xorBit false true = true := by
  rfl

theorem xor_true_false :
    xorBit true false = true := by
  rfl

theorem xor_true_true :
    xorBit true true = false := by
  rfl

theorem xor_comm (x y : Bool) :
    xorBit x y = xorBit y x := by
  cases x <;> cases y <;> rfl

theorem xor_self (x : Bool) :
    xorBit x x = false := by
  cases x <;> rfl

/-- Three sequential tapes and one finite control bit. -/
structure State where
  first : Tape
  second : Tape
  output : Tape
  halted : Bool
  deriving Repr, DecidableEq

def initialState (xs ys : List Bool) : State :=
  ⟨load xs, load ys,
    load (List.replicate xs.length false), false⟩

def storage (s : State) : Nat :=
  cells s.first + cells s.second + cells s.output

/-- One deterministic local transition.

    All three heads advance together when the current
    cells exist. Otherwise the machine halts.

    The transition inspects only the current symbols
    and the finite halted control state. -/
def tick (s : State) : State :=
  if s.halted then s
  else
    match read s.first, read s.second, read s.output with
    | some x, some y, some _ =>
      ⟨moveRight s.first,
       moveRight s.second,
       moveRight (write (xorBit x y) s.output),
       false⟩
    | _, _, _ =>
      { s with halted := true }

theorem initialize_first (xs ys : List Bool) :
    contents (initialState xs ys).first = xs := by
  exact load_contents xs

theorem initialize_second (xs ys : List Bool) :
    contents (initialState xs ys).second = ys := by
  exact load_contents ys

theorem initialize_storage (xs ys : List Bool) :
    storage (initialState xs ys) =
      2 * xs.length + ys.length := by
  simp [storage, initialState, load_cells]
  omega

theorem initialize_equal_storage (xs ys : List Bool)
    (h : xs.length = ys.length) :
    storage (initialState xs ys) = 3 * xs.length := by
  rw [initialize_storage, ← h]
  omega

theorem tick_halted (s : State) (h : s.halted = true) :
    tick s = s := by
  simp [tick, h]

theorem tick_first_contents (s : State) :
    contents (tick s).first = contents s.first := by
  unfold tick
  split
  · rfl
  · split <;> simp [moveRight_contents]

theorem tick_second_contents (s : State) :
    contents (tick s).second = contents s.second := by
  unfold tick
  split
  · rfl
  · split <;> simp [moveRight_contents]

theorem tick_storage (s : State) :
    storage (tick s) = storage s := by
  unfold tick
  split
  · rfl
  · split <;>
      simp [storage, moveRight_cells, write_cells]

theorem tick_coordinate
    (lx ly lo xs ys os : List Bool)
    (x y o : Bool) :
    tick
      ⟨⟨lx, x :: xs⟩,
       ⟨ly, y :: ys⟩,
       ⟨lo, o :: os⟩,
       false⟩ =
      ⟨⟨x :: lx, xs⟩,
       ⟨y :: ly, ys⟩,
       ⟨xorBit x y :: lo, os⟩,
       false⟩ := by
  rfl

theorem tick_end (lx ly lo : List Bool) :
    tick ⟨⟨lx, []⟩, ⟨ly, []⟩, ⟨lo, []⟩, false⟩ =
      ⟨⟨lx, []⟩, ⟨ly, []⟩, ⟨lo, []⟩, true⟩ := by
  rfl

/-- Bounded executable transition replay.

    The fuel is a semantic replay bound, not a claim
    that a machine must maintain a natural counter. -/
def execute : Nat → State → State
  | 0, s => s
  | n + 1, s => execute n (tick s)

theorem execute_storage (n : Nat) (s : State) :
    storage (execute n s) = storage s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute, ih, tick_storage]

theorem execute_first_contents (n : Nat) (s : State) :
    contents (execute n s).first = contents s.first := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute, ih, tick_first_contents]

theorem execute_second_contents (n : Nat) (s : State) :
    contents (execute n s).second = contents s.second := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute, ih, tick_second_contents]

theorem execute_append (n m : Nat) (s : State) :
    execute (n + m) s =
      execute m (execute n s) := by
  induction n generalizing s with
  | zero => simp [execute]
  | succ n ih =>
    rw [Nat.succ_add, execute, execute, ih]

/-- Actual state trace of the local transition system. -/
def executionTrace : Nat → State → List State
  | 0, s => [s]
  | n + 1, s => s :: executionTrace n (tick s)

def transitionCount (n : Nat) (s : State) : Nat :=
  (executionTrace n s).length - 1

theorem executionTrace_length (n : Nat) (s : State) :
    (executionTrace n s).length = n + 1 := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [executionTrace, List.length_cons, ih]

theorem transitionCount_exact (n : Nat) (s : State) :
    transitionCount n s = n := by
  simp [transitionCount, executionTrace_length]

theorem executionTrace_storage
    (n : Nat) (s t : State)
    (h : t ∈ executionTrace n s) :
    storage t = storage s := by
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
    · exact (ih (tick s) h).trans (tick_storage s)

/-- Mathematical list specification, separate from
    the transition evaluator. -/
def zipXor : List Bool → List Bool → List Bool
  | x :: xs, y :: ys => xorBit x y :: zipXor xs ys
  | _, _ => []

theorem zipXor_length
    (xs ys : List Bool)
    (h : xs.length = ys.length) :
    (zipXor xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.length_cons] at h
      have ht : xs.length = ys.length := by omega
      simp [zipXor, ih ys ht]

/-- After processing equal-length suffixes, every
    head is at its right boundary and the output
    contains the accumulated coordinatewise XOR. -/
theorem execute_suffix
    (xs ys os lx ly lo : List Bool)
    (hy : ys.length = xs.length)
    (ho : os.length = xs.length) :
    execute xs.length
      ⟨⟨lx, xs⟩, ⟨ly, ys⟩, ⟨lo, os⟩, false⟩ =
      ⟨⟨xs.reverse ++ lx, []⟩,
       ⟨ys.reverse ++ ly, []⟩,
       ⟨(zipXor xs ys).reverse ++ lo, []⟩,
       false⟩ := by
  induction xs generalizing ys os lx ly lo with
  | nil =>
    have hy0 : ys = [] := by
      simpa using hy
    have ho0 : os = [] := by
      simpa using ho
    subst ys
    subst os
    rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp at hy
    | cons y ys =>
      cases os with
      | nil => simp at ho
      | cons o os =>
        simp only [List.length_cons] at hy ho
        have hyt : ys.length = xs.length := by omega
        have hot : os.length = xs.length := by omega
        simp only [List.length_cons, execute,
          tick_coordinate]
        rw [ih ys os (x :: lx) (y :: ly)
          (xorBit x y :: lo) hyt hot]
        simp [zipXor, List.reverse_cons,
          List.append_assoc]

theorem execute_initialized
    (xs ys : List Bool)
    (h : xs.length = ys.length) :
    execute xs.length (initialState xs ys) =
      ⟨⟨xs.reverse, []⟩,
       ⟨ys.reverse, []⟩,
       ⟨(zipXor xs ys).reverse, []⟩,
       false⟩ := by
  have hy : ys.length = xs.length := h.symm
  have ho :
      (List.replicate xs.length false).length =
        xs.length := by simp
  simpa [initialState, load] using
    execute_suffix xs ys
      (List.replicate xs.length false)
      [] [] [] hy ho

/-- An additional local transition detects the end. -/
def finish (xs ys : List Bool) : State :=
  execute (xs.length + 1) (initialState xs ys)

theorem finish_state (xs ys : List Bool)
    (h : xs.length = ys.length) :
    finish xs ys =
      ⟨⟨xs.reverse, []⟩,
       ⟨ys.reverse, []⟩,
       ⟨(zipXor xs ys).reverse, []⟩,
       true⟩ := by
  unfold finish
  rw [execute_append, execute_initialized xs ys h]
  simp [execute, tick_end]

theorem finish_halted (xs ys : List Bool)
    (h : xs.length = ys.length) :
    (finish xs ys).halted = true := by
  rw [finish_state xs ys h]

def operationalAdd (xs ys : List Bool) : List Bool :=
  contents (finish xs ys).output

theorem operationalAdd_correct (xs ys : List Bool)
    (h : xs.length = ys.length) :
    operationalAdd xs ys = zipXor xs ys := by
  rw [operationalAdd, finish_state xs ys h]
  simp [contents]

theorem operationalAdd_length (xs ys : List Bool)
    (h : xs.length = ys.length) :
    (operationalAdd xs ys).length = xs.length := by
  rw [operationalAdd_correct xs ys h]
  exact zipXor_length xs ys h

theorem operationalAdd_transitions (xs ys : List Bool) :
    transitionCount (xs.length + 1)
      (initialState xs ys) = xs.length + 1 := by
  exact transitionCount_exact _ _

theorem operationalAdd_storage
    (xs ys : List Bool)
    (h : xs.length = ys.length)
    (t : State)
    (ht : t ∈ executionTrace (xs.length + 1)
      (initialState xs ys)) :
    storage t = 3 * xs.length := by
  rw [executionTrace_storage _ _ _ ht]
  exact initialize_equal_storage xs ys h

theorem operationalAdd_correct_cost_storage
    (xs ys : List Bool)
    (h : xs.length = ys.length) :
    operationalAdd xs ys = zipXor xs ys ∧
    (finish xs ys).halted = true ∧
    transitionCount (xs.length + 1)
      (initialState xs ys) = xs.length + 1 ∧
    (∀ t ∈ executionTrace (xs.length + 1)
      (initialState xs ys),
      storage t = 3 * xs.length) := by
  exact ⟨operationalAdd_correct xs ys h,
    finish_halted xs ys h,
    operationalAdd_transitions xs ys,
    fun t ht => operationalAdd_storage xs ys h t ht⟩

end ProjectedCensusFV2AdditionMachine

#print axioms ProjectedCensusFV2AdditionMachine.xor_false_false
#print axioms ProjectedCensusFV2AdditionMachine.xor_false_true
#print axioms ProjectedCensusFV2AdditionMachine.xor_true_false
#print axioms ProjectedCensusFV2AdditionMachine.xor_true_true
#print axioms ProjectedCensusFV2AdditionMachine.xor_comm
#print axioms ProjectedCensusFV2AdditionMachine.xor_self
#print axioms ProjectedCensusFV2AdditionMachine.initialize_first
#print axioms ProjectedCensusFV2AdditionMachine.initialize_second
#print axioms ProjectedCensusFV2AdditionMachine.initialize_storage
#print axioms ProjectedCensusFV2AdditionMachine.initialize_equal_storage
#print axioms ProjectedCensusFV2AdditionMachine.tick_halted
#print axioms ProjectedCensusFV2AdditionMachine.tick_first_contents
#print axioms ProjectedCensusFV2AdditionMachine.tick_second_contents
#print axioms ProjectedCensusFV2AdditionMachine.tick_storage
#print axioms ProjectedCensusFV2AdditionMachine.tick_coordinate
#print axioms ProjectedCensusFV2AdditionMachine.tick_end
#print axioms ProjectedCensusFV2AdditionMachine.execute_storage
#print axioms ProjectedCensusFV2AdditionMachine.execute_first_contents
#print axioms ProjectedCensusFV2AdditionMachine.execute_second_contents
#print axioms ProjectedCensusFV2AdditionMachine.execute_append
#print axioms ProjectedCensusFV2AdditionMachine.executionTrace_length
#print axioms ProjectedCensusFV2AdditionMachine.transitionCount_exact
#print axioms ProjectedCensusFV2AdditionMachine.executionTrace_storage
#print axioms ProjectedCensusFV2AdditionMachine.zipXor_length
#print axioms ProjectedCensusFV2AdditionMachine.execute_suffix
#print axioms ProjectedCensusFV2AdditionMachine.execute_initialized
#print axioms ProjectedCensusFV2AdditionMachine.finish_state
#print axioms ProjectedCensusFV2AdditionMachine.finish_halted
#print axioms ProjectedCensusFV2AdditionMachine.operationalAdd_correct
#print axioms ProjectedCensusFV2AdditionMachine.operationalAdd_length
#print axioms ProjectedCensusFV2AdditionMachine.operationalAdd_transitions
#print axioms ProjectedCensusFV2AdditionMachine.operationalAdd_storage
#print axioms ProjectedCensusFV2AdditionMachine.operationalAdd_correct_cost_storage
