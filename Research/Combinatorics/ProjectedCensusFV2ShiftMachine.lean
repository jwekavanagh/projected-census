import Research.Combinatorics.ProjectedCensusFV2AdditionMachine

set_option autoImplicit false

namespace ProjectedCensusFV2ShiftMachine

open ProjectedCensusFV2SequentialStorage
open ProjectedCensusFV2AdditionMachine (xorBit)

/-- Finite local Boolean multiplication. -/
def andBit : Bool → Bool → Bool
  | true, true => true
  | _, _ => false

theorem and_false (x : Bool) :
    andBit false x = false := by
  cases x <;> rfl

theorem and_true (x : Bool) :
    andBit true x = x := by
  cases x <;> rfl

theorem and_comm (x y : Bool) :
    andBit x y = andBit y x := by
  cases x <;> cases y <;> rfl

/-- Three finite-control phases followed by halt. -/
inductive Phase where
  | scan
  | rewind
  | emit
  | halt
  deriving Repr, DecidableEq

/-- The high coefficient and previous coefficient
    are retained in finite Boolean control. -/
structure State where
  input : Tape
  modulus : Tape
  output : Tape
  high : Bool
  prior : Bool
  phase : Phase
  deriving Repr, DecidableEq

def initialState (xs zs : List Bool) : State :=
  ⟨load xs, load zs,
    load (List.replicate xs.length false),
    false, false, .scan⟩

def storage (s : State) : Nat :=
  cells s.input + cells s.modulus + cells s.output

/-- Each transition inspects only local symbols,
    boundary conditions, and finite control. -/
def tick (s : State) : State :=
  match s.phase with
  | .scan =>
    match read s.input with
    | some x =>
      { s with
        input := moveRight s.input
        high := x }
    | none =>
      { s with phase := .rewind }
  | .rewind =>
    match s.input.left with
    | [] =>
      { s with phase := .emit }
    | _ :: _ =>
      { s with input := moveLeft s.input }
  | .emit =>
    match read s.input, read s.modulus, read s.output with
    | some x, some z, some _ =>
      { s with
        input := moveRight s.input
        modulus := moveRight s.modulus
        output := moveRight
          (write (xorBit s.prior (andBit s.high z))
            s.output)
        prior := x }
    | _, _, _ =>
      { s with phase := .halt }
  | .halt => s

theorem initial_storage (xs zs : List Bool) :
    storage (initialState xs zs) =
      2 * xs.length + zs.length := by
  simp [storage, initialState, load_cells]
  omega

theorem initial_equal_storage (xs zs : List Bool)
    (h : xs.length = zs.length) :
    storage (initialState xs zs) =
      3 * xs.length := by
  rw [initial_storage, ← h]
  omega

theorem tick_halt (s : State)
    (h : s.phase = .halt) :
    tick s = s := by
  simp [tick, h]

theorem tick_scan
    (l xs : List Bool) (x : Bool)
    (z o : Tape) (h p : Bool) :
    tick ⟨⟨l, x :: xs⟩, z, o, h, p, .scan⟩ =
      ⟨⟨x :: l, xs⟩, z, o, x, p, .scan⟩ := by
  rfl

theorem tick_scan_end
    (l : List Bool) (z o : Tape) (h p : Bool) :
    tick ⟨⟨l, []⟩, z, o, h, p, .scan⟩ =
      ⟨⟨l, []⟩, z, o, h, p, .rewind⟩ := by
  rfl

theorem tick_rewind
    (l xs : List Bool) (x : Bool)
    (z o : Tape) (h p : Bool) :
    tick ⟨⟨x :: l, xs⟩, z, o, h, p, .rewind⟩ =
      ⟨⟨l, x :: xs⟩, z, o, h, p, .rewind⟩ := by
  rfl

theorem tick_rewind_end
    (xs : List Bool) (z o : Tape) (h p : Bool) :
    tick ⟨⟨[], xs⟩, z, o, h, p, .rewind⟩ =
      ⟨⟨[], xs⟩, z, o, h, p, .emit⟩ := by
  rfl

theorem tick_emit
    (lx lz lo xs zs os : List Bool)
    (x z o h p : Bool) :
    tick
      ⟨⟨lx, x :: xs⟩,
       ⟨lz, z :: zs⟩,
       ⟨lo, o :: os⟩,
       h, p, .emit⟩ =
      ⟨⟨x :: lx, xs⟩,
       ⟨z :: lz, zs⟩,
       ⟨xorBit p (andBit h z) :: lo, os⟩,
       h, x, .emit⟩ := by
  rfl

theorem tick_emit_end
    (lx lz lo : List Bool) (h p : Bool) :
    tick
      ⟨⟨lx, []⟩, ⟨lz, []⟩, ⟨lo, []⟩,
       h, p, .emit⟩ =
      ⟨⟨lx, []⟩, ⟨lz, []⟩, ⟨lo, []⟩,
       h, p, .halt⟩ := by
  rfl

theorem tick_storage (s : State) :
    storage (tick s) = storage s := by
  unfold tick
  split
  · split <;> simp [storage, moveRight_cells]
  · split <;> simp [storage, moveLeft_cells]
  · split <;>
      simp [storage, moveRight_cells, write_cells]
  · rfl

theorem tick_input_contents (s : State) :
    contents (tick s).input = contents s.input := by
  unfold tick
  split
  · split <;> simp [moveRight_contents]
  · split <;> simp [moveLeft_contents]
  · split <;> simp [moveRight_contents]
  · rfl

theorem tick_modulus_contents (s : State) :
    contents (tick s).modulus =
      contents s.modulus := by
  unfold tick
  split
  · split <;> rfl
  · split <;> rfl
  · split <;> simp [moveRight_contents]
  · rfl

/-- Fuel is a semantic replay parameter, not a
    machine-maintained uncharged natural counter. -/
def execute : Nat → State → State
  | 0, s => s
  | n + 1, s => execute n (tick s)

theorem execute_append (n m : Nat) (s : State) :
    execute (n + m) s =
      execute m (execute n s) := by
  induction n generalizing s with
  | zero => simp [execute]
  | succ n ih =>
    rw [Nat.succ_add, execute, execute, ih]

theorem execute_storage (n : Nat) (s : State) :
    storage (execute n s) = storage s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute, ih, tick_storage]

theorem execute_input_contents (n : Nat) (s : State) :
    contents (execute n s).input =
      contents s.input := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute, ih, tick_input_contents]

theorem execute_modulus_contents (n : Nat) (s : State) :
    contents (execute n s).modulus =
      contents s.modulus := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [execute, ih, tick_modulus_contents]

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

/-- Independent specification of the highest
    coefficient obtained by a left-to-right scan. -/
def lastBit : List Bool → Bool → Bool
  | [], h => h
  | x :: xs, _ => lastBit xs x

theorem lastBit_append
    (xs ys : List Bool) (h : Bool) :
    lastBit (xs ++ ys) h =
      lastBit ys (lastBit xs h) := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, lastBit]
    exact ih x

theorem lastBit_snoc
    (xs : List Bool) (h x : Bool) :
    lastBit (xs ++ [x]) h = x := by
  rw [lastBit_append]
  rfl

/-- Scan the input using one transition per cell. -/
theorem execute_scan
    (xs l : List Bool)
    (z o : Tape) (h p : Bool) :
    execute xs.length
      ⟨⟨l, xs⟩, z, o, h, p, .scan⟩ =
      ⟨⟨xs.reverse ++ l, []⟩,
       z, o, lastBit xs h, p, .scan⟩ := by
  induction xs generalizing l h with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, execute, tick_scan]
    rw [ih (x :: l) x]
    simp [lastBit, List.reverse_cons, List.append_assoc]

/-- Rewind using one transition per cell. -/
theorem execute_rewind
    (l xs : List Bool)
    (z o : Tape) (h p : Bool) :
    execute l.length
      ⟨⟨l, xs⟩, z, o, h, p, .rewind⟩ =
      ⟨⟨[], l.reverse ++ xs⟩,
       z, o, h, p, .rewind⟩ := by
  induction l generalizing xs with
  | nil => rfl
  | cons x l ih =>
    simp only [List.length_cons, execute, tick_rewind]
    rw [ih (x :: xs)]
    simp [List.reverse_cons, List.append_assoc]

/-- Mathematical specification of the shifted
    coefficient stream. -/
def emitSpec (h : Bool) :
    Bool → List Bool → List Bool → List Bool
  | p, x :: xs, z :: zs =>
    xorBit p (andBit h z) :: emitSpec h x xs zs
  | _, _, _ => []

theorem emitSpec_length
    (h p : Bool) (xs zs : List Bool)
    (he : xs.length = zs.length) :
    (emitSpec h p xs zs).length = xs.length := by
  induction xs generalizing zs p with
  | nil => rfl
  | cons x xs ih =>
    cases zs with
    | nil => simp at he
    | cons z zs =>
      simp only [List.length_cons] at he
      have ht : xs.length = zs.length := by omega
      simp [emitSpec, ih x zs ht]

theorem execute_emit
    (xs zs os lx lz lo : List Bool)
    (h p : Bool)
    (hz : zs.length = xs.length)
    (ho : os.length = xs.length) :
    execute xs.length
      ⟨⟨lx, xs⟩, ⟨lz, zs⟩, ⟨lo, os⟩,
       h, p, .emit⟩ =
      ⟨⟨xs.reverse ++ lx, []⟩,
       ⟨zs.reverse ++ lz, []⟩,
       ⟨(emitSpec h p xs zs).reverse ++ lo, []⟩,
       h, lastBit xs p, .emit⟩ := by
  induction xs generalizing zs os lx lz lo p with
  | nil =>
    have hz0 : zs = [] := by simpa using hz
    have ho0 : os = [] := by simpa using ho
    subst zs
    subst os
    rfl
  | cons x xs ih =>
    cases zs with
    | nil => simp at hz
    | cons z zs =>
      cases os with
      | nil => simp at ho
      | cons o os =>
        simp only [List.length_cons] at hz ho
        have hzt : zs.length = xs.length := by omega
        have hot : os.length = xs.length := by omega
        simp only [List.length_cons, execute, tick_emit]
        rw [ih zs os (x :: lx) (z :: lz)
          (xorBit p (andBit h z) :: lo) x hzt hot]
        simp [emitSpec, lastBit, List.reverse_cons,
          List.append_assoc]

/-- Explicit phase boundaries. -/
def afterScan (xs zs : List Bool) : State :=
  execute (xs.length + 1) (initialState xs zs)

theorem afterScan_state (xs zs : List Bool) :
    afterScan xs zs =
      ⟨⟨xs.reverse, []⟩,
       load zs, load (List.replicate xs.length false),
       lastBit xs false, false, .rewind⟩ := by
  unfold afterScan
  rw [execute_append]
  simp only [initialState, load]
  rw [execute_scan]
  simp [execute, tick_scan_end]

def afterRewind (xs zs : List Bool) : State :=
  execute (xs.length + 1) (afterScan xs zs)

theorem afterRewind_state (xs zs : List Bool) :
    afterRewind xs zs =
      ⟨load xs, load zs,
       load (List.replicate xs.length false),
       lastBit xs false, false, .emit⟩ := by
  unfold afterRewind
  rw [afterScan_state, execute_append]
  have hr := execute_rewind xs.reverse []
    (load zs) (load (List.replicate xs.length false))
    (lastBit xs false) false
  simp only [List.length_reverse, List.reverse_reverse,
    List.append_nil] at hr
  rw [hr]
  simp [execute, tick_rewind_end, load]

def shiftSpec (xs zs : List Bool) : List Bool :=
  emitSpec (lastBit xs false) false xs zs

def finish (xs zs : List Bool) : State :=
  execute (xs.length + 1) (afterRewind xs zs)

theorem finish_state
    (xs zs : List Bool)
    (he : xs.length = zs.length) :
    finish xs zs =
      ⟨⟨xs.reverse, []⟩,
       ⟨zs.reverse, []⟩,
       ⟨(shiftSpec xs zs).reverse, []⟩,
       lastBit xs false, lastBit xs false, .halt⟩ := by
  unfold finish
  rw [afterRewind_state, execute_append]
  simp only [load]
  have hz : zs.length = xs.length := he.symm
  have ho :
      (List.replicate xs.length false).length =
        xs.length := by simp
  rw [execute_emit xs zs
    (List.replicate xs.length false)
    [] [] [] (lastBit xs false) false hz ho]
  simp [execute, tick_emit_end, shiftSpec]

theorem finish_halted
    (xs zs : List Bool)
    (he : xs.length = zs.length) :
    (finish xs zs).phase = .halt := by
  rw [finish_state xs zs he]

def operationalShift (xs zs : List Bool) : List Bool :=
  contents (finish xs zs).output

theorem operationalShift_correct
    (xs zs : List Bool)
    (he : xs.length = zs.length) :
    operationalShift xs zs = shiftSpec xs zs := by
  rw [operationalShift, finish_state xs zs he]
  simp [contents]

theorem operationalShift_length
    (xs zs : List Bool)
    (he : xs.length = zs.length) :
    (operationalShift xs zs).length = xs.length := by
  rw [operationalShift_correct xs zs he]
  exact emitSpec_length _ _ _ _ he

def shiftFuel (b : Nat) : Nat :=
  3 * b + 3

theorem finish_replay (xs zs : List Bool) :
    finish xs zs =
      execute (shiftFuel xs.length) (initialState xs zs) := by
  unfold finish afterRewind afterScan shiftFuel
  rw [← execute_append, ← execute_append]
  congr 1
  omega

theorem operationalShift_transitions
    (xs zs : List Bool) :
    transitionCount (shiftFuel xs.length)
      (initialState xs zs) =
        3 * xs.length + 3 := by
  rw [transitionCount_exact]
  rfl

theorem operationalShift_storage
    (xs zs : List Bool)
    (he : xs.length = zs.length)
    (t : State)
    (ht : t ∈ executionTrace (shiftFuel xs.length)
      (initialState xs zs)) :
    storage t = 3 * xs.length := by
  rw [executionTrace_storage _ _ _ ht]
  exact initial_equal_storage xs zs he

theorem operationalShift_correct_cost_storage
    (xs zs : List Bool)
    (he : xs.length = zs.length) :
    operationalShift xs zs = shiftSpec xs zs ∧
    (finish xs zs).phase = .halt ∧
    finish xs zs =
      execute (shiftFuel xs.length) (initialState xs zs) ∧
    transitionCount (shiftFuel xs.length)
      (initialState xs zs) = 3 * xs.length + 3 ∧
    (∀ t ∈ executionTrace (shiftFuel xs.length)
      (initialState xs zs),
      storage t = 3 * xs.length) := by
  exact ⟨operationalShift_correct xs zs he,
    finish_halted xs zs he,
    finish_replay xs zs,
    operationalShift_transitions xs zs,
    fun t ht => operationalShift_storage xs zs he t ht⟩

end ProjectedCensusFV2ShiftMachine

#print axioms ProjectedCensusFV2ShiftMachine.and_false
#print axioms ProjectedCensusFV2ShiftMachine.and_true
#print axioms ProjectedCensusFV2ShiftMachine.and_comm
#print axioms ProjectedCensusFV2ShiftMachine.initial_storage
#print axioms ProjectedCensusFV2ShiftMachine.initial_equal_storage
#print axioms ProjectedCensusFV2ShiftMachine.tick_halt
#print axioms ProjectedCensusFV2ShiftMachine.tick_scan
#print axioms ProjectedCensusFV2ShiftMachine.tick_scan_end
#print axioms ProjectedCensusFV2ShiftMachine.tick_rewind
#print axioms ProjectedCensusFV2ShiftMachine.tick_rewind_end
#print axioms ProjectedCensusFV2ShiftMachine.tick_emit
#print axioms ProjectedCensusFV2ShiftMachine.tick_emit_end
#print axioms ProjectedCensusFV2ShiftMachine.tick_storage
#print axioms ProjectedCensusFV2ShiftMachine.tick_input_contents
#print axioms ProjectedCensusFV2ShiftMachine.tick_modulus_contents
#print axioms ProjectedCensusFV2ShiftMachine.execute_append
#print axioms ProjectedCensusFV2ShiftMachine.execute_storage
#print axioms ProjectedCensusFV2ShiftMachine.execute_input_contents
#print axioms ProjectedCensusFV2ShiftMachine.execute_modulus_contents
#print axioms ProjectedCensusFV2ShiftMachine.executionTrace_length
#print axioms ProjectedCensusFV2ShiftMachine.transitionCount_exact
#print axioms ProjectedCensusFV2ShiftMachine.executionTrace_storage
#print axioms ProjectedCensusFV2ShiftMachine.lastBit_append
#print axioms ProjectedCensusFV2ShiftMachine.lastBit_snoc
#print axioms ProjectedCensusFV2ShiftMachine.execute_scan
#print axioms ProjectedCensusFV2ShiftMachine.execute_rewind
#print axioms ProjectedCensusFV2ShiftMachine.emitSpec_length
#print axioms ProjectedCensusFV2ShiftMachine.execute_emit
#print axioms ProjectedCensusFV2ShiftMachine.afterScan_state
#print axioms ProjectedCensusFV2ShiftMachine.afterRewind_state
#print axioms ProjectedCensusFV2ShiftMachine.finish_state
#print axioms ProjectedCensusFV2ShiftMachine.finish_halted
#print axioms ProjectedCensusFV2ShiftMachine.operationalShift_correct
#print axioms ProjectedCensusFV2ShiftMachine.operationalShift_length
#print axioms ProjectedCensusFV2ShiftMachine.finish_replay
#print axioms ProjectedCensusFV2ShiftMachine.operationalShift_transitions
#print axioms ProjectedCensusFV2ShiftMachine.operationalShift_storage
#print axioms ProjectedCensusFV2ShiftMachine.operationalShift_correct_cost_storage
