import Lean

set_option autoImplicit false

namespace ProjectedCensusFV2SequentialStorage

/-- A finite binary tape with a movable head.
    The left segment is stored in reverse order. -/
structure Tape where
  left : List Bool
  right : List Bool
  deriving Repr, DecidableEq

def contents (t : Tape) : List Bool :=
  t.left.reverse ++ t.right

def cells (t : Tape) : Nat :=
  t.left.length + t.right.length

def position (t : Tape) : Nat :=
  t.left.length

def load (xs : List Bool) : Tape :=
  ⟨[], xs⟩

def read (t : Tape) : Option Bool :=
  t.right.head?

/-- Moving right transfers one cell across the head.
    At the right boundary the tape remains unchanged. -/
def moveRight (t : Tape) : Tape :=
  match t.right with
  | [] => t
  | x :: xs => ⟨x :: t.left, xs⟩

/-- Moving left transfers one cell across the head.
    At the left boundary the tape remains unchanged. -/
def moveLeft (t : Tape) : Tape :=
  match t.left with
  | [] => t
  | x :: xs => ⟨xs, x :: t.right⟩

/-- Writing replaces the current cell.
    No cell is allocated at the right boundary. -/
def write (v : Bool) (t : Tape) : Tape :=
  match t.right with
  | [] => t
  | _ :: xs => ⟨t.left, v :: xs⟩

theorem load_contents (xs : List Bool) :
    contents (load xs) = xs := by
  simp [contents, load]

theorem load_cells (xs : List Bool) :
    cells (load xs) = xs.length := by
  simp [cells, load]

theorem load_position (xs : List Bool) :
    position (load xs) = 0 := by
  rfl

theorem contents_length (t : Tape) :
    (contents t).length = cells t := by
  simp [contents, cells]

theorem position_le_cells (t : Tape) :
    position t ≤ cells t := by
  unfold position cells
  omega

theorem read_loaded (xs : List Bool) :
    read (load xs) = xs.head? := by
  rfl

theorem read_current (l : List Bool) (x : Bool)
    (r : List Bool) :
    read ⟨l, x :: r⟩ = some x := by
  rfl

theorem read_boundary (l : List Bool) :
    read ⟨l, []⟩ = none := by
  rfl

theorem moveRight_contents (t : Tape) :
    contents (moveRight t) = contents t := by
  rcases t with ⟨l, r⟩
  cases r with
  | nil => rfl
  | cons x xs =>
    simp [moveRight, contents, List.append_assoc]

theorem moveLeft_contents (t : Tape) :
    contents (moveLeft t) = contents t := by
  rcases t with ⟨l, r⟩
  cases l with
  | nil => rfl
  | cons x xs =>
    simp [moveLeft, contents, List.append_assoc]

theorem moveRight_cells (t : Tape) :
    cells (moveRight t) = cells t := by
  rw [← contents_length, moveRight_contents,
    contents_length]

theorem moveLeft_cells (t : Tape) :
    cells (moveLeft t) = cells t := by
  rw [← contents_length, moveLeft_contents,
    contents_length]

theorem moveRight_position (l : List Bool)
    (x : Bool) (r : List Bool) :
    position (moveRight ⟨l, x :: r⟩) =
      position ⟨l, x :: r⟩ + 1 := by
  rfl

theorem moveLeft_position (l : List Bool)
    (x : Bool) (r : List Bool) :
    position (moveLeft ⟨x :: l, r⟩) + 1 =
      position ⟨x :: l, r⟩ := by
  rfl

theorem moveRight_boundary (l : List Bool) :
    moveRight ⟨l, []⟩ = ⟨l, []⟩ := by
  rfl

theorem moveLeft_boundary (r : List Bool) :
    moveLeft ⟨[], r⟩ = ⟨[], r⟩ := by
  rfl

theorem moveLeft_moveRight (l : List Bool)
    (x : Bool) (r : List Bool) :
    moveLeft (moveRight ⟨l, x :: r⟩) =
      ⟨l, x :: r⟩ := by
  rfl

theorem moveRight_moveLeft (l : List Bool)
    (x : Bool) (r : List Bool) :
    moveRight (moveLeft ⟨x :: l, r⟩) =
      ⟨x :: l, r⟩ := by
  rfl

theorem write_contents (l : List Bool)
    (x v : Bool) (r : List Bool) :
    contents (write v ⟨l, x :: r⟩) =
      l.reverse ++ v :: r := by
  rfl

theorem write_cells (v : Bool) (t : Tape) :
    cells (write v t) = cells t := by
  rcases t with ⟨l, r⟩
  cases r <;> rfl

theorem write_position (v : Bool) (t : Tape) :
    position (write v t) = position t := by
  rcases t with ⟨l, r⟩
  cases r <;> rfl

theorem read_write (l : List Bool)
    (x v : Bool) (r : List Bool) :
    read (write v ⟨l, x :: r⟩) = some v := by
  rfl

theorem write_boundary (v : Bool) (l : List Bool) :
    write v ⟨l, []⟩ = ⟨l, []⟩ := by
  rfl

/-- A finite instruction alphabet.
    Each constructor denotes one local tape transition. -/
inductive Instruction where
  | left
  | right
  | readBit
  | writeBit (value : Bool)
  deriving Repr, DecidableEq

structure Configuration where
  tape : Tape
  observed : Option Bool
  deriving Repr, DecidableEq

def start (xs : List Bool) : Configuration :=
  ⟨load xs, none⟩

def step (op : Instruction)
    (c : Configuration) : Configuration :=
  match op with
  | .left => ⟨moveLeft c.tape, c.observed⟩
  | .right => ⟨moveRight c.tape, c.observed⟩
  | .readBit => ⟨c.tape, read c.tape⟩
  | .writeBit v => ⟨write v c.tape, c.observed⟩

def run : List Instruction →
    Configuration → Configuration
  | [], c => c
  | op :: ops, c => run ops (step op c)

theorem step_cells (op : Instruction)
    (c : Configuration) :
    cells (step op c).tape = cells c.tape := by
  cases op <;>
    simp [step, moveLeft_cells, moveRight_cells,
      write_cells]

theorem run_cells (ops : List Instruction)
    (c : Configuration) :
    cells (run ops c).tape = cells c.tape := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    rw [run, ih, step_cells]

theorem run_append (a b : List Instruction)
    (c : Configuration) :
    run (a ++ b) c = run b (run a c) := by
  induction a generalizing c with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.cons_append, run]
    exact ih (step op c)

/-- The execution trace contains the initial
    configuration and every subsequent configuration. -/
def trace : List Instruction →
    Configuration → List Configuration
  | [], c => [c]
  | op :: ops, c => c :: trace ops (step op c)

theorem trace_length (ops : List Instruction)
    (c : Configuration) :
    (trace ops c).length = ops.length + 1 := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    simp only [trace, List.length_cons, ih]

theorem trace_last (ops : List Instruction)
    (c : Configuration) :
    (trace ops c).getLast? = some (run ops c) := by
  induction ops generalizing c with
  | nil => rfl
  | cons op ops ih =>
    cases ops with
    | nil => rfl
    | cons next rest =>
      simpa [trace, run] using ih (step op c)

theorem trace_cells (ops : List Instruction)
    (c d : Configuration)
    (h : d ∈ trace ops c) :
    cells d.tape = cells c.tape := by
  induction ops generalizing c with
  | nil =>
    have hd : d = c := by
      simpa [trace] using h
    subst d
    rfl
  | cons op ops ih =>
    simp only [trace, List.mem_cons] at h
    rcases h with h | h
    · subst d
      rfl
    · exact (ih (step op c) h).trans
        (step_cells op c)

/-- Transition count is derived from the actual
    execution trace, excluding its initial state. -/
def transitions (ops : List Instruction)
    (c : Configuration) : Nat :=
  (trace ops c).length - 1

theorem transitions_exact (ops : List Instruction)
    (c : Configuration) :
    transitions ops c = ops.length := by
  simp [transitions, trace_length]

theorem transitions_append (a b : List Instruction)
    (c : Configuration) :
    transitions (a ++ b) c =
      transitions a c + transitions b (run a c) := by
  simp [transitions_exact]

/-- The transition program for sequential movement. -/
def rightProgram (n : Nat) : List Instruction :=
  List.replicate n .right

def leftProgram (n : Nat) : List Instruction :=
  List.replicate n .left

theorem rightProgram_cost (n : Nat)
    (c : Configuration) :
    transitions (rightProgram n) c = n := by
  simp [rightProgram, transitions_exact]

theorem leftProgram_cost (n : Nat)
    (c : Configuration) :
    transitions (leftProgram n) c = n := by
  simp [leftProgram, transitions_exact]

/-- Sequentially execute one right transition per
    element of the specified pre. -/
theorem rightProgram_split (pre suffix l : List Bool)
    (observed : Option Bool) :
    run (rightProgram pre.length)
      ⟨⟨l, pre ++ suffix⟩, observed⟩ =
      ⟨⟨pre.reverse ++ l, suffix⟩, observed⟩ := by
  induction pre generalizing l with
  | nil =>
    simp [rightProgram, run]
  | cons x xs ih =>
    simp only [List.length_cons, rightProgram,
      List.replicate_succ, List.cons_append, run,
      step, moveRight]
    have h := ih (x :: l)
    simpa [rightProgram, List.reverse_cons,
      List.append_assoc] using h

theorem leftProgram_split (pre suffix l : List Bool)
    (observed : Option Bool) :
    run (leftProgram pre.length)
      ⟨⟨pre ++ l, suffix⟩, observed⟩ =
      ⟨⟨l, pre.reverse ++ suffix⟩, observed⟩ := by
  induction pre generalizing suffix with
  | nil =>
    simp [leftProgram, run]
  | cons x xs ih =>
    simp only [List.length_cons, leftProgram,
      List.replicate_succ, List.cons_append, run,
      step, moveLeft]
    have h := ih (x :: suffix)
    simpa [leftProgram, List.reverse_cons,
      List.append_assoc] using h

theorem rightProgram_loaded (pre suffix : List Bool) :
    run (rightProgram pre.length)
      (start (pre ++ suffix)) =
      ⟨⟨pre.reverse, suffix⟩, none⟩ := by
  simpa [start, load] using
    rightProgram_split pre suffix [] none

/-- A read at a sequentially specified index. -/
def readProgram (i : Nat) : List Instruction :=
  rightProgram i ++ [.readBit]

/-- A write at a sequentially specified index. -/
def writeProgram (i : Nat) (v : Bool) :
    List Instruction :=
  rightProgram i ++ [.writeBit v]

theorem readProgram_correct (pre suffix : List Bool)
    (x : Bool) :
    (run (readProgram pre.length)
      (start (pre ++ x :: suffix))).observed =
      some x := by
  rw [readProgram, run_append, rightProgram_loaded]
  rfl

theorem writeProgram_correct (pre suffix : List Bool)
    (x v : Bool) :
    contents
      (run (writeProgram pre.length v)
        (start (pre ++ x :: suffix))).tape =
      pre ++ v :: suffix := by
  rw [writeProgram, run_append, rightProgram_loaded]
  simp [run, step, write, contents]

theorem readProgram_cost (i : Nat)
    (c : Configuration) :
    transitions (readProgram i) c = i + 1 := by
  simp [readProgram, rightProgram, transitions_exact]

theorem writeProgram_cost (i : Nat) (v : Bool)
    (c : Configuration) :
    transitions (writeProgram i v) c = i + 1 := by
  simp [writeProgram, rightProgram, transitions_exact]

theorem readProgram_bounded (xs : List Bool)
    (i : Nat) (h : i < xs.length) :
    transitions (readProgram i) (start xs) ≤
      xs.length := by
  rw [readProgram_cost]
  omega

theorem writeProgram_bounded (xs : List Bool)
    (i : Nat) (v : Bool) (h : i < xs.length) :
    transitions (writeProgram i v) (start xs) ≤
      xs.length := by
  rw [writeProgram_cost]
  omega

theorem readProgram_index (xs : List Bool)
    (i : Nat) (h : i < xs.length) :
    (run (readProgram i) (start xs)).observed =
      xs[i]? := by
  induction i generalizing xs with
  | zero =>
    cases xs with
    | nil => simp at h
    | cons x rest => rfl
  | succ i ih =>
    cases xs with
    | nil => simp at h
    | cons x rest =>
      have hi : i < rest.length := by
        simp only [List.length_cons] at h
        omega
      have hs : (rest.take i).length = i := by
        simp [List.length_take, Nat.min_eq_left
          (Nat.le_of_lt hi)]
      have hsplit :
          rest.take i ++ rest.drop i = rest :=
        List.take_append_drop i rest
      cases hd : rest.drop i with
      | nil =>
        have hl := congrArg List.length hsplit
        simp [hd, hs] at hl
        omega
      | cons y ys =>
        have hrest :
            rest.take i ++ y :: ys = rest := by
          simpa [hd] using hsplit
        have hc := readProgram_correct
          (x :: rest.take i) ys y
        simp only [List.length_cons, hs,
          List.cons_append] at hc
        rw [hrest] at hc
        rw [hc]
        have hg :
            (rest.take i ++ y :: ys)[i]? = some y := by
          rw [List.getElem?_append_right]
          · simp [hs]
          · omega
        simpa [hrest] using hg.symm

/-- Every visited configuration retains the original
    number of binary tape cells. -/
theorem fixed_storage_execution (xs : List Bool)
    (ops : List Instruction) (d : Configuration)
    (h : d ∈ trace ops (start xs)) :
    cells d.tape = xs.length := by
  rw [trace_cells ops (start xs) d h]
  exact load_cells xs

theorem read_correct_cost_storage
    (pre suffix : List Bool) (x : Bool) :
    let xs := pre ++ x :: suffix
    let ops := readProgram pre.length
    (run ops (start xs)).observed = some x ∧
    transitions ops (start xs) ≤ xs.length ∧
    (∀ d ∈ trace ops (start xs),
      cells d.tape = xs.length) := by
  dsimp only
  refine ⟨readProgram_correct pre suffix x, ?_, ?_⟩
  · rw [readProgram_cost]
    simp only [List.length_append, List.length_cons]
    omega
  · intro d h
    exact fixed_storage_execution _ _ d h

theorem write_correct_cost_storage
    (pre suffix : List Bool) (x v : Bool) :
    let xs := pre ++ x :: suffix
    let ops := writeProgram pre.length v
    contents (run ops (start xs)).tape =
      pre ++ v :: suffix ∧
    transitions ops (start xs) ≤ xs.length ∧
    (∀ d ∈ trace ops (start xs),
      cells d.tape = xs.length) := by
  dsimp only
  refine ⟨writeProgram_correct pre suffix x v,
    ?_, ?_⟩
  · rw [writeProgram_cost]
    simp only [List.length_append, List.length_cons]
    omega
  · intro d h
    exact fixed_storage_execution _ _ d h

end ProjectedCensusFV2SequentialStorage

#print axioms ProjectedCensusFV2SequentialStorage.load_contents
#print axioms ProjectedCensusFV2SequentialStorage.load_cells
#print axioms ProjectedCensusFV2SequentialStorage.load_position
#print axioms ProjectedCensusFV2SequentialStorage.contents_length
#print axioms ProjectedCensusFV2SequentialStorage.position_le_cells
#print axioms ProjectedCensusFV2SequentialStorage.read_loaded
#print axioms ProjectedCensusFV2SequentialStorage.read_current
#print axioms ProjectedCensusFV2SequentialStorage.read_boundary
#print axioms ProjectedCensusFV2SequentialStorage.moveRight_contents
#print axioms ProjectedCensusFV2SequentialStorage.moveLeft_contents
#print axioms ProjectedCensusFV2SequentialStorage.moveRight_cells
#print axioms ProjectedCensusFV2SequentialStorage.moveLeft_cells
#print axioms ProjectedCensusFV2SequentialStorage.moveRight_position
#print axioms ProjectedCensusFV2SequentialStorage.moveLeft_position
#print axioms ProjectedCensusFV2SequentialStorage.moveRight_boundary
#print axioms ProjectedCensusFV2SequentialStorage.moveLeft_boundary
#print axioms ProjectedCensusFV2SequentialStorage.moveLeft_moveRight
#print axioms ProjectedCensusFV2SequentialStorage.moveRight_moveLeft
#print axioms ProjectedCensusFV2SequentialStorage.write_contents
#print axioms ProjectedCensusFV2SequentialStorage.write_cells
#print axioms ProjectedCensusFV2SequentialStorage.write_position
#print axioms ProjectedCensusFV2SequentialStorage.read_write
#print axioms ProjectedCensusFV2SequentialStorage.write_boundary
#print axioms ProjectedCensusFV2SequentialStorage.step_cells
#print axioms ProjectedCensusFV2SequentialStorage.run_cells
#print axioms ProjectedCensusFV2SequentialStorage.run_append
#print axioms ProjectedCensusFV2SequentialStorage.trace_length
#print axioms ProjectedCensusFV2SequentialStorage.trace_last
#print axioms ProjectedCensusFV2SequentialStorage.trace_cells
#print axioms ProjectedCensusFV2SequentialStorage.transitions_exact
#print axioms ProjectedCensusFV2SequentialStorage.transitions_append
#print axioms ProjectedCensusFV2SequentialStorage.rightProgram_cost
#print axioms ProjectedCensusFV2SequentialStorage.leftProgram_cost
#print axioms ProjectedCensusFV2SequentialStorage.rightProgram_split
#print axioms ProjectedCensusFV2SequentialStorage.leftProgram_split
#print axioms ProjectedCensusFV2SequentialStorage.rightProgram_loaded
#print axioms ProjectedCensusFV2SequentialStorage.readProgram_correct
#print axioms ProjectedCensusFV2SequentialStorage.writeProgram_correct
#print axioms ProjectedCensusFV2SequentialStorage.readProgram_cost
#print axioms ProjectedCensusFV2SequentialStorage.writeProgram_cost
#print axioms ProjectedCensusFV2SequentialStorage.readProgram_bounded
#print axioms ProjectedCensusFV2SequentialStorage.writeProgram_bounded
#print axioms ProjectedCensusFV2SequentialStorage.readProgram_index
#print axioms ProjectedCensusFV2SequentialStorage.fixed_storage_execution
#print axioms ProjectedCensusFV2SequentialStorage.read_correct_cost_storage
#print axioms ProjectedCensusFV2SequentialStorage.write_correct_cost_storage
