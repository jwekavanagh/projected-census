import Research.Combinatorics.ProjectedCensusFV2OperationalAddition
import Research.Combinatorics.ProjectedCensusFV2ShiftMachine

set_option autoImplicit false

namespace ProjectedCensusFV2OperationalShift

open ProjectedCensusFV2Search
open ProjectedCensusFV2OperationalAddition
open ProjectedCensusFV2ShiftMachine
open ProjectedCensusFV2ShiftCost

/-- Boolean multiplication agrees with binary
    field multiplication. -/
theorem decodeBit_andBit (x y : Bool) :
    decodeBit (andBit x y) =
      decodeBit x * decodeBit y := by
  cases x <;> cases y <;> decide

theorem encodeBit_zero :
    encodeBit (0 : ZMod 2) = false := by
  decide

theorem encodeBit_one :
    encodeBit (1 : ZMod 2) = true := by
  decide

theorem encodeBit_mul (x y : ZMod 2) :
    encodeBit (x * y) =
      andBit (encodeBit x) (encodeBit y) := by
  have h := decodeBit_andBit
    (encodeBit x) (encodeBit y)
  rw [decodeBit_encodeBit, decodeBit_encodeBit] at h
  have hh := congrArg encodeBit h
  rw [encodeBit_decodeBit] at hh
  exact hh.symm

theorem binary_sub_eq_add (x y : ZMod 2) :
    x - y = x + y := by
  fin_cases x <;> fin_cases y <;> rfl

theorem encodeBit_sub (x y : ZMod 2) :
    encodeBit (x - y) =
      ProjectedCensusFV2AdditionMachine.xorBit
        (encodeBit x) (encodeBit y) := by
  rw [binary_sub_eq_add, encodeBit_add]

/-- Independent coordinate description of the
    predecessor coefficient, including the boundary. -/
def predecessor {b : Nat}
    (x : Fin b → Bool) (p : Bool)
    (i : Fin b) : Bool :=
  if h : i.val = 0 then p
  else x ⟨i.val - 1, by omega⟩

theorem predecessor_zero {b : Nat}
    (x : Fin (b + 1) → Bool) (p : Bool) :
    predecessor x p 0 = p := by
  simp [predecessor]

theorem predecessor_succ {b : Nat}
    (x : Fin (b + 1) → Bool) (p : Bool)
    (i : Fin b) :
    predecessor x p i.succ =
      predecessor (fun j : Fin b => x j.succ)
        (x 0) i := by
  unfold predecessor
  split
  · rename_i h
    simp [Fin.val_succ] at h
  · split
    · rename_i hi
      have he :
          (⟨i.succ.val - 1, by omega⟩ :
            Fin (b + 1)) = 0 := by
        apply Fin.ext
        simp [Fin.val_succ, hi]
      rw [he]
    · congr 1
      apply Fin.ext
      simp only [Fin.val_succ]
      omega

/-- The recursive emission specification agrees
    with the coordinatewise predecessor formula. -/
theorem emitSpec_ofFn :
    ∀ (b : Nat) (h p : Bool)
      (x z : Fin b → Bool),
      emitSpec h p (List.ofFn x) (List.ofFn z) =
        List.ofFn (fun i =>
          ProjectedCensusFV2AdditionMachine.xorBit
            (predecessor x p i) (andBit h (z i))) := by
  intro b
  induction b with
  | zero =>
    intro h p x z
    simp [emitSpec]
  | succ b ih =>
    intro h p x z
    rw [List.ofFn_succ, List.ofFn_succ,
      List.ofFn_succ]
    simp only [emitSpec, predecessor_zero]
    congr 1
    rw [ih]
    congr 1
    funext i
    rw [predecessor_succ]

/-- Scanning a nonempty coordinate list retrieves
    its highest-index coefficient. -/
theorem lastBit_ofFn_succ :
    ∀ (b : Nat) (x : Fin (b + 1) → Bool)
      (p : Bool),
      lastBit (List.ofFn x) p = x (Fin.last b) := by
  intro b
  induction b with
  | zero =>
    intro x p
    rw [List.ofFn_succ]
    simp [lastBit]
  | succ b ih =>
    intro x p
    rw [List.ofFn_succ]
    simp only [lastBit]
    rw [ih]
    have he : (Fin.last b).succ = Fin.last (b + 1) := by
      apply Fin.ext
      rfl
    rw [he]

/-- An in-range canonical coefficient lookup is
    exactly the corresponding finite coordinate. -/
theorem get_in_range {b : Nat}
    (x : Bits b) (i : Fin b) :
    get x i.val = x i := by
  simp [ProjectedCensusFV2Search.get, i.isLt]

theorem predecessor_encode {b : Nat}
    (x : Bits b) (i : Fin b) :
    predecessor (fun j => encodeBit (x j))
      false i =
      encodeBit
        (if i.val = 0 then 0
          else get x (i.val - 1)) := by
  unfold predecessor
  split
  · rename_i hi
    simp [hi, encodeBit_zero]
  · rename_i hi
    simp only [if_neg hi]
    have he :
        get x (i.val - 1) =
          x ⟨i.val - 1, by omega⟩ := by
      exact get_in_range x
        ⟨i.val - 1, by omega⟩
    rw [he]

theorem lastBit_serialize {b : Nat}
    (x : Bits b) :
    lastBit (serialize x) false =
      encodeBit (get x (b - 1)) := by
  cases b with
  | zero =>
    simp [serialize, lastBit,
      ProjectedCensusFV2Search.get, encodeBit_zero]
  | succ b =>
    unfold serialize
    rw [lastBit_ofFn_succ]
    congr 1
    have he := get_in_range x (Fin.last b)
    simpa using he.symm

/-- Canonical quotient-generator shift agrees
    coordinatewise with the binary recurrence. -/
theorem shift_coordinate {b : Nat}
    (z x : Bits b) (i : Fin b) :
    ProjectedCensusFV2Shift.shift z x i =
      (if i.val = 0 then 0
        else get x (i.val - 1)) -
        get x (b - 1) * z i := by
  unfold ProjectedCensusFV2Shift.shift
  rw [ProjectedCensusFV2Shift.cache_eq]

theorem shiftSpec_serialized {b : Nat}
    (z x : Bits b) :
    shiftSpec (serialize x) (serialize z) =
      serialize (ProjectedCensusFV2Shift.shift z x) := by
  unfold shiftSpec
  rw [lastBit_serialize]
  unfold serialize
  rw [emitSpec_ofFn]
  congr 1
  funext i
  rw [predecessor_encode, shift_coordinate,
    encodeBit_sub, encodeBit_mul]

/-- Machine-level shift computes the canonical
    algebraic shift on serialized coordinates. -/
theorem operationalShift_serialized {b : Nat}
    (z x : Bits b) :
    operationalShift (serialize x) (serialize z) =
      serialize (ProjectedCensusFV2Shift.shift z x) := by
  have he :
      (serialize x).length = (serialize z).length := by
    simp [serialize_length]
  rw [operationalShift_correct _ _ he]
  exact shiftSpec_serialized z x

theorem operationalShift_counted {b : Nat}
    (z x : Bits b) :
    operationalShift (serialize x) (serialize z) =
      serialize (countedShift z x).1 := by
  rw [operationalShift_serialized, countedShift_value]

theorem operationalShift_width {b : Nat}
    (z x : Bits b) :
    (operationalShift (serialize x)
      (serialize z)).length = b := by
  rw [operationalShift_serialized, serialize_length]

/-- Decode the actual output of the shift machine. -/
def operationalFieldShift {b : Nat}
    (z x : Bits b) : Bits b :=
  deserialize
    (operationalShift (serialize x) (serialize z))
    (operationalShift_width z x)

theorem operationalFieldShift_correct {b : Nat}
    (z x : Bits b) :
    operationalFieldShift z x =
      ProjectedCensusFV2Shift.shift z x := by
  unfold operationalFieldShift
  have h := operationalShift_serialized z x
  have transport :
      forall (xs ys : List Bool)
        (hx : xs.length = b)
        (hy : ys.length = b),
        xs = ys ->
        deserialize xs hx = deserialize ys hy := by
    intro xs ys hx hy he
    subst ys
    rfl
  exact (transport _ _ _ _ h).trans
    (deserialize_serialize
      (ProjectedCensusFV2Shift.shift z x))

theorem operationalFieldShift_counted {b : Nat}
    (z x : Bits b) :
    operationalFieldShift z x =
      (countedShift z x).1 := by
  rw [operationalFieldShift_correct, countedShift_value]

theorem operationalFieldShift_halted {b : Nat}
    (z x : Bits b) :
    (ProjectedCensusFV2ShiftMachine.finish
      (serialize x) (serialize z)).phase = .halt := by
  apply finish_halted
  simp [serialize_length]

theorem operationalFieldShift_transitions {b : Nat}
    (z x : Bits b) :
    ProjectedCensusFV2ShiftMachine.transitionCount
      (shiftFuel (serialize x).length)
      (ProjectedCensusFV2ShiftMachine.initialState
        (serialize x) (serialize z)) =
          3 * b + 3 := by
  rw [operationalShift_transitions, serialize_length]

theorem operationalFieldShift_storage {b : Nat}
    (z x : Bits b)
    (t : ProjectedCensusFV2ShiftMachine.State)
    (ht : t ∈
      ProjectedCensusFV2ShiftMachine.executionTrace
        (shiftFuel (serialize x).length)
        (ProjectedCensusFV2ShiftMachine.initialState
          (serialize x) (serialize z))) :
    ProjectedCensusFV2ShiftMachine.storage t =
      3 * b := by
  have he :
      (serialize x).length = (serialize z).length := by
    simp [serialize_length]
  rw [operationalShift_storage _ _ he t ht,
    serialize_length]

/-- Combined canonical correctness and local
    machine resource contract. -/
theorem operationalFieldShift_correct_cost_storage
    {b : Nat} (z x : Bits b) :
    operationalFieldShift z x =
      (countedShift z x).1 ∧
    (ProjectedCensusFV2ShiftMachine.finish
      (serialize x) (serialize z)).phase = .halt ∧
    ProjectedCensusFV2ShiftMachine.transitionCount
      (shiftFuel (serialize x).length)
      (ProjectedCensusFV2ShiftMachine.initialState
        (serialize x) (serialize z)) =
          3 * b + 3 ∧
    (∀ t ∈
      ProjectedCensusFV2ShiftMachine.executionTrace
        (shiftFuel (serialize x).length)
        (ProjectedCensusFV2ShiftMachine.initialState
          (serialize x) (serialize z)),
      ProjectedCensusFV2ShiftMachine.storage t =
        3 * b) := by
  exact ⟨operationalFieldShift_counted z x,
    operationalFieldShift_halted z x,
    operationalFieldShift_transitions z x,
    fun t ht =>
      operationalFieldShift_storage z x t ht⟩

end ProjectedCensusFV2OperationalShift

#print axioms ProjectedCensusFV2OperationalShift.decodeBit_andBit
#print axioms ProjectedCensusFV2OperationalShift.encodeBit_zero
#print axioms ProjectedCensusFV2OperationalShift.encodeBit_one
#print axioms ProjectedCensusFV2OperationalShift.encodeBit_mul
#print axioms ProjectedCensusFV2OperationalShift.binary_sub_eq_add
#print axioms ProjectedCensusFV2OperationalShift.encodeBit_sub
#print axioms ProjectedCensusFV2OperationalShift.predecessor_zero
#print axioms ProjectedCensusFV2OperationalShift.predecessor_succ
#print axioms ProjectedCensusFV2OperationalShift.emitSpec_ofFn
#print axioms ProjectedCensusFV2OperationalShift.lastBit_ofFn_succ
#print axioms ProjectedCensusFV2OperationalShift.get_in_range
#print axioms ProjectedCensusFV2OperationalShift.predecessor_encode
#print axioms ProjectedCensusFV2OperationalShift.lastBit_serialize
#print axioms ProjectedCensusFV2OperationalShift.shift_coordinate
#print axioms ProjectedCensusFV2OperationalShift.shiftSpec_serialized
#print axioms ProjectedCensusFV2OperationalShift.operationalShift_serialized
#print axioms ProjectedCensusFV2OperationalShift.operationalShift_counted
#print axioms ProjectedCensusFV2OperationalShift.operationalShift_width
#print axioms ProjectedCensusFV2OperationalShift.operationalFieldShift_correct
#print axioms ProjectedCensusFV2OperationalShift.operationalFieldShift_counted
#print axioms ProjectedCensusFV2OperationalShift.operationalFieldShift_halted
#print axioms ProjectedCensusFV2OperationalShift.operationalFieldShift_transitions
#print axioms ProjectedCensusFV2OperationalShift.operationalFieldShift_storage
#print axioms ProjectedCensusFV2OperationalShift.operationalFieldShift_correct_cost_storage
