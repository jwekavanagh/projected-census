import Research.Combinatorics.ProjectedCensusFV2ShiftCost
import Research.Combinatorics.ProjectedCensusFV2AdditionMachine

set_option autoImplicit false

namespace ProjectedCensusFV2OperationalAddition

open ProjectedCensusFV2Search
open ProjectedCensusFV2AdditionMachine
open ProjectedCensusFV2ShiftCost

/-- Boolean representation of a binary field symbol. -/
def encodeBit (x : ZMod 2) : Bool :=
  decide (x = 1)

def decodeBit (x : Bool) : ZMod 2 :=
  if x then 1 else 0

theorem decodeBit_encodeBit (x : ZMod 2) :
    decodeBit (encodeBit x) = x := by
  fin_cases x
  · change decodeBit (encodeBit (0 : ZMod 2)) = 0
    decide
  · change decodeBit (encodeBit (1 : ZMod 2)) = 1
    decide

theorem encodeBit_decodeBit (x : Bool) :
    encodeBit (decodeBit x) = x := by
  cases x <;> decide

theorem xorBit_add (x y : Bool) :
    decodeBit (xorBit x y) =
      decodeBit x + decodeBit y := by
  cases x <;> cases y <;> decide

theorem encodeBit_add (x y : ZMod 2) :
    encodeBit (x + y) =
      xorBit (encodeBit x) (encodeBit y) := by
  have h := xorBit_add (encodeBit x) (encodeBit y)
  rw [decodeBit_encodeBit, decodeBit_encodeBit] at h
  have hh := congrArg encodeBit h
  rw [encodeBit_decodeBit] at hh
  exact hh.symm

/-- Serialized canonical coordinates in increasing
    finite-index order. -/
def serialize {b : Nat} (x : Bits b) : List Bool :=
  List.ofFn (fun i => encodeBit (x i))

def deserialize {b : Nat} (xs : List Bool)
    (h : xs.length = b) : Bits b :=
  fun i => decodeBit
    (xs.get ⟨i.val, by rw [h]; exact i.isLt⟩)

theorem serialize_length {b : Nat} (x : Bits b) :
    (serialize x).length = b := by
  simp [serialize]

theorem deserialize_serialize {b : Nat} (x : Bits b) :
    deserialize (serialize x) (serialize_length x) = x := by
  funext i
  simp [deserialize, serialize, decodeBit_encodeBit]

theorem serialize_deserialize {b : Nat}
    (xs : List Bool) (h : xs.length = b) :
    serialize (deserialize xs h) = xs := by
  apply List.ext_getElem
  · simp [serialize, h]
  · intro i hi hj
    simp [serialize, deserialize, encodeBit_decodeBit]

theorem serialize_injective (b : Nat) :
    Function.Injective (@serialize b) := by
  intro x y h
  funext i
  have hi := congrArg (fun xs : List Bool => xs[i.val]?) h
  have hx : i.val < (serialize x).length := by
    rw [serialize_length]
    exact i.isLt
  have hy : i.val < (serialize y).length := by
    rw [serialize_length]
    exact i.isLt
  have he :
      encodeBit (x i) = encodeBit (y i) := by
    simpa [serialize, List.getElem?_eq_getElem,
      i.isLt] using hi
  have hd := congrArg decodeBit he
  simpa only [decodeBit_encodeBit] using hd

theorem zipXor_ofFn :
    ∀ (b : Nat) (x y : Fin b → Bool),
      zipXor (List.ofFn x) (List.ofFn y) =
        List.ofFn (fun i => xorBit (x i) (y i)) := by
  intro b
  induction b with
  | zero =>
    intro x y
    simp [zipXor]
  | succ b ih =>
    intro x y
    rw [List.ofFn_succ, List.ofFn_succ,
      List.ofFn_succ]
    simp only [zipXor]
    rw [ih]

theorem serialize_add {b : Nat} (x y : Bits b) :
    zipXor (serialize x) (serialize y) =
      serialize (x + y) := by
  unfold serialize
  rw [zipXor_ofFn]
  congr 1
  funext i
  change xorBit (encodeBit (x i)) (encodeBit (y i)) =
    encodeBit (x i + y i)
  exact (encodeBit_add (x i) (y i)).symm

theorem operationalAdd_serialized
    {b : Nat} (x y : Bits b) :
    operationalAdd (serialize x) (serialize y) =
      serialize (x + y) := by
  rw [operationalAdd_correct]
  · exact serialize_add x y
  · simp [serialize_length]

theorem operationalAdd_counted
    {b : Nat} (x y : Bits b) :
    operationalAdd (serialize x) (serialize y) =
      serialize (countedAdd x y).1 := by
  rw [operationalAdd_serialized, countedAdd_value,
    ProjectedCensusFV2Shift.cache_eq]

theorem operationalAdd_width
    {b : Nat} (x y : Bits b) :
    (operationalAdd (serialize x) (serialize y)).length =
      b := by
  rw [operationalAdd_serialized, serialize_length]

def operationalFieldAdd
    {b : Nat} (x y : Bits b) : Bits b :=
  deserialize
    (operationalAdd (serialize x) (serialize y))
    (operationalAdd_width x y)

theorem operationalFieldAdd_correct
    {b : Nat} (x y : Bits b) :
    operationalFieldAdd x y = x + y := by
  unfold operationalFieldAdd
  have h := operationalAdd_serialized x y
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
    (deserialize_serialize (x + y))

theorem operationalFieldAdd_counted
    {b : Nat} (x y : Bits b) :
    operationalFieldAdd x y = (countedAdd x y).1 := by
  rw [operationalFieldAdd_correct, countedAdd_value,
    ProjectedCensusFV2Shift.cache_eq]

theorem operationalFieldAdd_transitions
    {b : Nat} (x y : Bits b) :
    transitionCount ((serialize x).length + 1)
      (initialState (serialize x) (serialize y)) =
        b + 1 := by
  rw [transitionCount_exact, serialize_length]

theorem operationalFieldAdd_storage
    {b : Nat} (x y : Bits b)
    (t : State)
    (ht : t ∈ executionTrace ((serialize x).length + 1)
      (initialState (serialize x) (serialize y))) :
    storage t = 3 * b := by
  have h :
      (serialize x).length = (serialize y).length := by
    simp [serialize_length]
  rw [operationalAdd_storage _ _ h t ht,
    serialize_length]

theorem operationalFieldAdd_correct_cost_storage
    {b : Nat} (x y : Bits b) :
    operationalFieldAdd x y = (countedAdd x y).1 ∧
    transitionCount ((serialize x).length + 1)
      (initialState (serialize x) (serialize y)) =
        b + 1 ∧
    (∀ t ∈ executionTrace ((serialize x).length + 1)
      (initialState (serialize x) (serialize y)),
      storage t = 3 * b) := by
  exact ⟨operationalFieldAdd_counted x y,
    operationalFieldAdd_transitions x y,
    fun t ht => operationalFieldAdd_storage x y t ht⟩

end ProjectedCensusFV2OperationalAddition

#print axioms ProjectedCensusFV2OperationalAddition.decodeBit_encodeBit
#print axioms ProjectedCensusFV2OperationalAddition.encodeBit_decodeBit
#print axioms ProjectedCensusFV2OperationalAddition.xorBit_add
#print axioms ProjectedCensusFV2OperationalAddition.encodeBit_add
#print axioms ProjectedCensusFV2OperationalAddition.serialize_length
#print axioms ProjectedCensusFV2OperationalAddition.deserialize_serialize
#print axioms ProjectedCensusFV2OperationalAddition.serialize_deserialize
#print axioms ProjectedCensusFV2OperationalAddition.serialize_injective
#print axioms ProjectedCensusFV2OperationalAddition.zipXor_ofFn
#print axioms ProjectedCensusFV2OperationalAddition.serialize_add
#print axioms ProjectedCensusFV2OperationalAddition.operationalAdd_serialized
#print axioms ProjectedCensusFV2OperationalAddition.operationalAdd_counted
#print axioms ProjectedCensusFV2OperationalAddition.operationalAdd_width
#print axioms ProjectedCensusFV2OperationalAddition.operationalFieldAdd_correct
#print axioms ProjectedCensusFV2OperationalAddition.operationalFieldAdd_counted
#print axioms ProjectedCensusFV2OperationalAddition.operationalFieldAdd_transitions
#print axioms ProjectedCensusFV2OperationalAddition.operationalFieldAdd_storage
#print axioms ProjectedCensusFV2OperationalAddition.operationalFieldAdd_correct_cost_storage
