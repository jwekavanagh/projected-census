import Research.Combinatorics.ProjectedCensusFV2MultiplicationPasses

set_option autoImplicit false

namespace ProjectedCensusFV2MultiplicationCorrectness

open ProjectedCensusFV2SequentialStorage
open ProjectedCensusFV2MultiplicationMachine
open ProjectedCensusFV2MultiplicationPasses
open ProjectedCensusFV2ShiftMachine
  (lastBit shiftSpec emitSpec)

/-- A generalized round boundary retains the processed
    multiplier prefix and arbitrary finite-control bits. -/
def boundary
    (xs ys zs as processed : List Bool)
    (c h p : Bool) : State :=
  { multiplicand := load xs
    multiplier := ⟨processed, ys⟩
    modulus := load zs
    accumulator := load as
    coefficient := c
    high := h
    prior := p
    phase := .select }

/-- List-level rolling multiplication specification.
    The multiplier is consumed from its least
    significant coefficient onward. -/
def multiplySpec (zs : List Bool) :
    List Bool → List Bool → List Bool → List Bool
  | [], _, as => as
  | c :: ys, xs, as =>
    multiplySpec zs ys
      (shiftSpec xs zs)
      (accumulateSpec c xs as)

theorem multiplySpec_nil
    (zs xs as : List Bool) :
    multiplySpec zs [] xs as = as := by
  rfl

theorem multiplySpec_cons
    (zs xs ys as : List Bool) (c : Bool) :
    multiplySpec zs (c :: ys) xs as =
      multiplySpec zs ys
        (shiftSpec xs zs)
        (accumulateSpec c xs as) := by
  rfl

theorem shiftSpec_width
    (xs zs : List Bool)
    (hz : xs.length = zs.length) :
    (shiftSpec xs zs).length = xs.length := by
  unfold shiftSpec
  exact emitSpec_length _ _ _ _ hz

theorem multiplySpec_width
    (zs ys xs as : List Bool)
    (hz : xs.length = zs.length)
    (ha : xs.length = as.length) :
    (multiplySpec zs ys xs as).length =
      xs.length := by
  induction ys generalizing xs as with
  | nil =>
    simpa [multiplySpec] using ha.symm
  | cons c ys ih =>
    rw [multiplySpec_cons]
    have hs := shiftSpec_width xs zs hz
    have hac := accumulateSpec_length c xs as ha
    rw [ih (shiftSpec xs zs)
      (accumulateSpec c xs as)
      (hs.trans hz)
      (hs.trans hac.symm)]
    exact hs

/-- Selection resets the finite control needed
    by the accumulation and shift passes. -/
theorem boundary_select
    (xs ys zs as processed : List Bool)
    (c oldC oldH oldP : Bool) :
    tick
      (boundary xs (c :: ys) zs as processed
        oldC oldH oldP) =
      { boundary xs (c :: ys) zs as processed
          oldC oldH oldP with
        coefficient := c
        high := false
        prior := false
        phase := .accumulate } := by
  rfl

/-- A complete nonempty multiplier round executes
    selection, accumulation, rewind, shift, rewind,
    and multiplier-head advancement. -/
theorem execute_round
    (xs ys zs as processed : List Bool)
    (c oldC oldH oldP : Bool)
    (hz : xs.length = zs.length)
    (ha : xs.length = as.length) :
    execute (roundFuel xs.length)
      (boundary xs (c :: ys) zs as processed
        oldC oldH oldP) =
      boundary
        (shiftSpec xs zs)
        ys zs
        (accumulateSpec c xs as)
        (c :: processed)
        c
        (lastBit xs false)
        (lastBit xs false) := by
  let s := boundary xs (c :: ys) zs as processed
    oldC oldH oldP
  let t := { s with
    coefficient := c
    high := false
    prior := false
    phase := .accumulate }
  have hselect : execute 1 s = t := by
    rfl
  have hacc := accumulate_and_rewind xs as ha t
  have hacc' :
      execute (2 * (xs.length + 1)) t =
        { t with
          accumulator :=
            load (accumulateSpec c xs as)
          high := lastBit xs false
          prior := false
          phase := .shift } := by
    simpa [t, s, boundary] using hacc
  let u := { t with
    accumulator := load (accumulateSpec c xs as)
    high := lastBit xs false
    prior := false
    phase := .shift }
  have hshift := shift_and_rewind_spec xs zs hz u
  have hshift' :
      execute (2 * (xs.length + 1)) u =
        { u with
          multiplicand := load (shiftSpec xs zs)
          prior := lastBit xs false
          phase := .advance } := by
    simpa [u, t, s, boundary] using hshift
  let v := { u with
    multiplicand := load (shiftSpec xs zs)
    prior := lastBit xs false
    phase := .advance }
  have hadvance :
      execute 1 v =
        boundary
          (shiftSpec xs zs)
          ys zs
          (accumulateSpec c xs as)
          (c :: processed)
          c
          (lastBit xs false)
          (lastBit xs false) := by
    rfl
  change execute (roundFuel xs.length) s = _
  rw [roundFuel_decomposition]
  rw [execute_add, execute_add, execute_add]
  rw [hselect, hacc']
  change execute 1
    (execute (2 * (xs.length + 1)) u) = _
  rw [hshift']
  exact hadvance

/-- An exhausted multiplier halts in one transition
    without changing the accumulator. -/
theorem execute_empty_boundary
    (xs zs as processed : List Bool)
    (c h p : Bool) :
    execute 1
      (boundary xs [] zs as processed c h p) =
      { boundary xs [] zs as processed c h p with
        phase := .halt } := by
  rfl

/-- Generalized semantic invariant:
    every remaining multiplier bit is processed,
    the machine halts, and the accumulator agrees
    with the recursive list specification. -/
theorem execute_remaining
    (zs ys xs as processed : List Bool)
    (c h p : Bool)
    (hz : xs.length = zs.length)
    (ha : xs.length = as.length) :
    let final :=
      execute (ys.length * roundFuel xs.length + 1)
        (boundary xs ys zs as processed c h p)
    final.phase = .halt ∧
      contents final.accumulator =
        multiplySpec zs ys xs as := by
  induction ys generalizing xs as processed c h p with
  | nil =>
    simp only [List.length_nil, Nat.zero_mul,
      Nat.zero_add, multiplySpec_nil]
    rw [execute_empty_boundary]
    simp [boundary, load_contents]
  | cons bit ys ih =>
    have hf :
        (bit :: ys).length * roundFuel xs.length + 1 =
          roundFuel xs.length +
            (ys.length * roundFuel xs.length + 1) := by
      simp only [List.length_cons, Nat.add_mul,
        Nat.one_mul]
      omega
    dsimp only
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
    simpa only [multiplySpec_cons] using hr

theorem initial_boundary
    (xs ys zs : List Bool) :
    initialState xs ys zs =
      boundary xs ys zs
        (List.replicate xs.length false)
        [] false false false := by
  rfl

/-- Full machine execution halts within the
    specified local-transition horizon. -/
theorem finish_correct
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length) :
    (finish xs ys zs).phase = .halt ∧
      operationalMultiply xs ys zs =
        multiplySpec zs ys xs
          (List.replicate xs.length false) := by
  have ha :
      xs.length =
        (List.replicate xs.length false).length := by
    simp
  have hr := execute_remaining
    zs ys xs (List.replicate xs.length false)
    [] false false false hz ha
  rw [hy] at hr
  simpa [finish, operationalMultiply,
    multiplicationFuel, initial_boundary] using hr

theorem finish_halted
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length) :
    (finish xs ys zs).phase = .halt := by
  exact (finish_correct xs ys zs hy hz).1

theorem operationalMultiply_correct
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length) :
    operationalMultiply xs ys zs =
      multiplySpec zs ys xs
        (List.replicate xs.length false) := by
  exact (finish_correct xs ys zs hy hz).2

theorem operationalMultiply_width
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length) :
    (operationalMultiply xs ys zs).length =
      xs.length := by
  rw [operationalMultiply_correct xs ys zs hy hz]
  apply multiplySpec_width
  · exact hz
  · simp

/-- Exact scheduled execution horizon.
    This is not yet a first-halt theorem. -/
theorem scheduled_transitions
    (xs ys zs : List Bool) :
    transitionCount (multiplicationFuel xs.length)
      (initialState xs ys zs) =
        4 * xs.length^2 + 6 * xs.length + 1 := by
  rw [transitionCount_exact]
  unfold multiplicationFuel roundFuel
  ring

theorem scheduled_transitions_quadratic
    (xs ys zs : List Bool)
    (hb : 1 ≤ xs.length) :
    transitionCount (multiplicationFuel xs.length)
      (initialState xs ys zs) ≤
        11 * xs.length^2 := by
  rw [scheduled_transitions]
  have h :
      xs.length ≤ xs.length * xs.length := by
    simpa using Nat.mul_le_mul_left xs.length hb
  nlinarith

/-- Every state along the scheduled execution
    uses exactly four width-b binary tapes. -/
theorem scheduled_storage
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : zs.length = xs.length)
    (t : State)
    (ht : t ∈ executionTrace
      (multiplicationFuel xs.length)
      (initialState xs ys zs)) :
    storage t = 4 * xs.length := by
  rw [trace_storage _ _ _ ht]
  exact initialState_storage_equal xs ys zs hy hz

/-- Combined list-level operational contract.
    Initialization and extraction are excluded
    from the local-transition horizon. -/
theorem operational_contract
    (xs ys zs : List Bool)
    (hy : ys.length = xs.length)
    (hz : xs.length = zs.length) :
    (finish xs ys zs).phase = .halt ∧
    operationalMultiply xs ys zs =
      multiplySpec zs ys xs
        (List.replicate xs.length false) ∧
    (operationalMultiply xs ys zs).length =
      xs.length ∧
    transitionCount (multiplicationFuel xs.length)
      (initialState xs ys zs) =
        4 * xs.length^2 + 6 * xs.length + 1 ∧
    (∀ t : State,
      t ∈ executionTrace
        (multiplicationFuel xs.length)
        (initialState xs ys zs) →
      storage t = 4 * xs.length) := by
  exact ⟨
    finish_halted xs ys zs hy hz,
    operationalMultiply_correct xs ys zs hy hz,
    operationalMultiply_width xs ys zs hy hz,
    scheduled_transitions xs ys zs,
    fun t ht =>
      scheduled_storage xs ys zs hy hz.symm t ht
  ⟩

end ProjectedCensusFV2MultiplicationCorrectness
