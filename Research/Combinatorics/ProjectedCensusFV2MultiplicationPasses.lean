import Research.Combinatorics.ProjectedCensusFV2MultiplicationMachine

set_option autoImplicit false

namespace ProjectedCensusFV2MultiplicationPasses

open ProjectedCensusFV2SequentialStorage
open ProjectedCensusFV2MultiplicationMachine
open ProjectedCensusFV2AdditionMachine (xorBit)
open ProjectedCensusFV2ShiftMachine
  (andBit lastBit emitSpec shiftSpec)

/-- List-level specification of conditional accumulation. -/
def accumulateSpec (c : Bool) :
    List Bool → List Bool → List Bool
  | x :: xs, a :: rest =>
    xorBit a (andBit c x) ::
      accumulateSpec c xs rest
  | _, _ => []

theorem accumulateSpec_length
    (c : Bool) (xs as : List Bool)
    (h : xs.length = as.length) :
    (accumulateSpec c xs as).length = xs.length := by
  induction xs generalizing as with
  | nil =>
    simp [accumulateSpec]
  | cons x xs ih =>
    cases as with
    | nil =>
      simp at h
    | cons a rest =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [accumulateSpec, ih rest h]

theorem accumulateSpec_false
    (xs as : List Bool)
    (h : xs.length = as.length) :
    accumulateSpec false xs as = as := by
  induction xs generalizing as with
  | nil =>
    have ha : as = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using h.symm
    subst as
    rfl
  | cons x xs ih =>
    cases as with
    | nil =>
      simp at h
    | cons a rest =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases x <;> cases a <;>
        simp [accumulateSpec, andBit, xorBit, ih rest h]

theorem accumulateSpec_true
    (xs as : List Bool)
    (h : xs.length = as.length) :
    accumulateSpec true xs as =
      List.zipWith xorBit as xs := by
  induction xs generalizing as with
  | nil =>
    have ha : as = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using h.symm
    subst as
    rfl
  | cons x xs ih =>
    cases as with
    | nil =>
      simp at h
    | cons a rest =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases x <;> cases a <;>
        simp [accumulateSpec, andBit, xorBit, ih rest h]

/-- Generalized accumulation scan.

    lx and la are the already processed reverse prefixes.
    xs and as are the unprocessed suffixes.

    The theorem includes the boundary transition into
    rewindInput, and preserves every unrelated state field.
-/
theorem accumulate_pass
    (xs as : List Bool)
    (h : xs.length = as.length)
    (lx la : List Bool)
    (s : State) :
    execute (xs.length + 1)
      { s with
        multiplicand := ⟨lx, xs⟩
        accumulator := ⟨la, as⟩
        phase := .accumulate } =
      { s with
        multiplicand := ⟨xs.reverse ++ lx, []⟩
        accumulator :=
          ⟨(accumulateSpec s.coefficient xs as).reverse
            ++ la, []⟩
        high := lastBit xs s.high
        phase := .rewindInput } := by
  induction xs generalizing as lx la s with
  | nil =>
    have ha : as = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using h.symm
    subst as
    simp [execute, tick, ProjectedCensusFV2SequentialStorage.read, accumulateSpec, lastBit]
  | cons x xs ih =>
    cases as with
    | nil =>
      simp at h
    | cons a rest =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.length_cons]
      rw [execute_succ]
      simp only [tick, ProjectedCensusFV2SequentialStorage.read, List.head?,
        moveRight, write]
      have hr := ih rest h
        (x :: lx)
        (xorBit a (andBit s.coefficient x) :: la)
        { s with high := x }
      simpa [accumulateSpec, lastBit,
        List.reverse_cons, List.append_assoc] using hr

/-- Rewind multiplicand and accumulator together.
    Both reverse prefixes have equal lengths. -/
theorem rewind_input_pass
    (lx la rx ra : List Bool)
    (h : lx.length = la.length)
    (s : State) :
    execute (lx.length + 1)
      { s with
        multiplicand := ⟨lx, rx⟩
        accumulator := ⟨la, ra⟩
        phase := .rewindInput } =
      { s with
        multiplicand := load (lx.reverse ++ rx)
        accumulator := load (la.reverse ++ ra)
        prior := false
        phase := .shift } := by
  induction lx generalizing la rx ra s with
  | nil =>
    have ha : la = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using h.symm
    subst la
    simp [execute, tick, load]
  | cons x lx ih =>
    cases la with
    | nil =>
      simp at h
    | cons a la =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.length_cons]
      rw [execute_succ]
      simp only [tick, moveLeft]
      have hr := ih la (x :: rx) (a :: ra) h s
      simpa [List.reverse_cons, List.append_assoc] using hr

/-- Generalized in-place shift scan.

    The old current multiplicand bit becomes prior.
    The reduction bit high remains fixed.
    Processed cells are overwritten without allocation.
-/
theorem shift_pass
    (xs zs : List Bool)
    (h : xs.length = zs.length)
    (lx lz : List Bool)
    (s : State) :
    execute (xs.length + 1)
      { s with
        multiplicand := ⟨lx, xs⟩
        modulus := ⟨lz, zs⟩
        phase := .shift } =
      { s with
        multiplicand :=
          ⟨(emitSpec s.high s.prior xs zs).reverse
            ++ lx, []⟩
        modulus := ⟨zs.reverse ++ lz, []⟩
        prior := lastBit xs s.prior
        phase := .rewindOutput } := by
  induction xs generalizing zs lx lz s with
  | nil =>
    have hz : zs = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using h.symm
    subst zs
    simp [execute, tick, ProjectedCensusFV2SequentialStorage.read, emitSpec, lastBit]
  | cons x xs ih =>
    cases zs with
    | nil =>
      simp at h
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.length_cons]
      rw [execute_succ]
      simp only [tick, ProjectedCensusFV2SequentialStorage.read, List.head?,
        moveRight, write]
      have hr := ih zs h
        (xorBit s.prior (andBit s.high z) :: lx)
        (z :: lz)
        { s with prior := x }
      simpa [emitSpec, lastBit,
        List.reverse_cons, List.append_assoc] using hr

/-- Rewind the overwritten multiplicand and modulus.
    This pass leaves the accumulator untouched. -/
theorem rewind_output_pass
    (lx lz rx rz : List Bool)
    (h : lx.length = lz.length)
    (s : State) :
    execute (lx.length + 1)
      { s with
        multiplicand := ⟨lx, rx⟩
        modulus := ⟨lz, rz⟩
        phase := .rewindOutput } =
      { s with
        multiplicand := load (lx.reverse ++ rx)
        modulus := load (lz.reverse ++ rz)
        phase := .advance } := by
  induction lx generalizing lz rx rz s with
  | nil =>
    have hz : lz = [] := by
      apply List.length_eq_zero_iff.mp
      simpa using h.symm
    subst lz
    simp [execute, tick, load]
  | cons x lx ih =>
    cases lz with
    | nil =>
      simp at h
    | cons z lz =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [List.length_cons]
      rw [execute_succ]
      simp only [tick, moveLeft]
      have hr := ih lz (x :: rx) (z :: rz) h s
      simpa [List.reverse_cons, List.append_assoc] using hr

theorem emitSpec_length
    (high prior : Bool)
    (xs zs : List Bool)
    (h : xs.length = zs.length) :
    (emitSpec high prior xs zs).length = xs.length := by
  induction xs generalizing zs prior with
  | nil =>
    simp [emitSpec]
  | cons x xs ih =>
    cases zs with
    | nil =>
      simp at h
    | cons z zs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [emitSpec, ih x zs h]

theorem shiftSpec_length
    (xs zs : List Bool)
    (h : xs.length = zs.length) :
    (shiftSpec xs zs).length = xs.length := by
  unfold shiftSpec
  exact emitSpec_length _ _ xs zs h

/-- Accumulation from left-aligned tapes. -/
theorem accumulate_loaded
    (xs as : List Bool)
    (h : xs.length = as.length)
    (s : State) :
    execute (xs.length + 1)
      { s with
        multiplicand := load xs
        accumulator := load as
        phase := .accumulate } =
      { s with
        multiplicand := ⟨xs.reverse, []⟩
        accumulator :=
          ⟨(accumulateSpec s.coefficient xs as).reverse,
            []⟩
        high := lastBit xs s.high
        phase := .rewindInput } := by
  simpa [load] using accumulate_pass xs as h [] [] s

/-- Shift from left-aligned tapes. -/
theorem shift_loaded
    (xs zs : List Bool)
    (h : xs.length = zs.length)
    (s : State) :
    execute (xs.length + 1)
      { s with
        multiplicand := load xs
        modulus := load zs
        phase := .shift } =
      { s with
        multiplicand :=
          ⟨(emitSpec s.high s.prior xs zs).reverse, []⟩
        modulus := ⟨zs.reverse, []⟩
        prior := lastBit xs s.prior
        phase := .rewindOutput } := by
  simpa [load] using shift_pass xs zs h [] [] s

/-- Complete accumulation and input rewind.
    Exactly two passes, each including its boundary step. -/
theorem accumulate_and_rewind
    (xs as : List Bool)
    (h : xs.length = as.length)
    (s : State) :
    execute (2 * (xs.length + 1))
      { s with
        multiplicand := load xs
        accumulator := load as
        phase := .accumulate } =
      { s with
        multiplicand := load xs
        accumulator :=
          load (accumulateSpec s.coefficient xs as)
        high := lastBit xs s.high
        prior := false
        phase := .shift } := by
  have hf :
      2 * (xs.length + 1) =
        (xs.length + 1) + (xs.length + 1) := by
    omega
  rw [hf, execute_add, accumulate_loaded xs as h s]
  have hl :
      xs.reverse.length =
        (accumulateSpec s.coefficient xs as).reverse.length := by
    simp [accumulateSpec_length _ _ _ h]
  have hr := rewind_input_pass
    xs.reverse
    (accumulateSpec s.coefficient xs as).reverse
    [] [] hl
    { s with high := lastBit xs s.high }
  simpa using hr

/-- Complete shift and output rewind. -/
theorem shift_and_rewind
    (xs zs : List Bool)
    (h : xs.length = zs.length)
    (s : State) :
    execute (2 * (xs.length + 1))
      { s with
        multiplicand := load xs
        modulus := load zs
        phase := .shift } =
      { s with
        multiplicand :=
          load (emitSpec s.high s.prior xs zs)
        modulus := load zs
        prior := lastBit xs s.prior
        phase := .advance } := by
  have hf :
      2 * (xs.length + 1) =
        (xs.length + 1) + (xs.length + 1) := by
    omega
  rw [hf, execute_add, shift_loaded xs zs h s]
  have hl :
      (emitSpec s.high s.prior xs zs).reverse.length =
        zs.reverse.length := by
    simp [emitSpec_length _ _ _ _ h, h]
  have hr := rewind_output_pass
    (emitSpec s.high s.prior xs zs).reverse
    zs.reverse
    [] [] hl
    { s with prior := lastBit xs s.prior }
  simpa [emitSpec_length _ _ _ _ h] using hr

/-- The shift specification is recovered when the
    high bit was obtained from the preceding scan. -/
theorem shift_and_rewind_spec
    (xs zs : List Bool)
    (h : xs.length = zs.length)
    (s : State) :
    execute (2 * (xs.length + 1))
      { s with
        multiplicand := load xs
        modulus := load zs
        high := lastBit xs false
        prior := false
        phase := .shift } =
      { s with
        multiplicand := load (shiftSpec xs zs)
        modulus := load zs
        high := lastBit xs false
        prior := lastBit xs false
        phase := .advance } := by
  simpa [shiftSpec] using
    shift_and_rewind xs zs h
      { s with high := lastBit xs false, prior := false }

theorem roundFuel_decomposition (b : Nat) :
    roundFuel b =
      1 + 2 * (b + 1) + 2 * (b + 1) + 1 := by
  unfold roundFuel
  omega

end ProjectedCensusFV2MultiplicationPasses
