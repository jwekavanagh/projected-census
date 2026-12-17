module
public import Research.Combinatorics.ProjectedCensusFV2LayerMachine

@[expose] public section
namespace ProjectedCensusFV2BaseTime
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)
open ProjectedCensusFV2Envelope (serialize reply_count)
open ProjectedCensusFV2RangeLoop (Index params row generate)
open ProjectedCensusFV2UnaryMath (params_spec)
open ProjectedCensusFV2ListScan (pack strip data emit)
open ProjectedCensusFV2ListEmit (each loop mapWords mapBits)
open ProjectedCensusFV2UnaryEq (branch)
open ProjectedCensusFV2WordOps
open ProjectedCensusFV2TupleClock (entry_length)
open ProjectedCensusFV2BitTab
open ProjectedCensusFV2Uniform (size base)
open ProjectedCensusFV2Inverse (scale scale_bounds)
open ProjectedCensusFV2Search (Bits select vectors)
open ProjectedCensusFV2FieldWire (FieldTime word)
open ProjectedCensusFV2FieldProduct (oneTime product powers)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2UnaryMath (mul power)
open ProjectedCensusFV2ModulusTime (selectTime)
variable {m n j : α → ℕ}

def F (m : ℕ) := (base m).F
instance fieldF (m : ℕ) : Field (F m) := (base m).field
instance decF (m : ℕ) : DecidableEq (F m) := (base m).dec

def reprF {m : ℕ} (a : F m) : Word := word (n := size m) a
abbrev FT (x : α → Word) {m : α → ℕ} (v : (i : α) → F (m i)) :=
  Poly x (fun i => reprF (v i))

theorem logTime (hm : NatTime x m) : NatTime x (fun i => Nat.clog 2 (m i)) := by
  have e (n : ℕ) : Nat.clog 2 n = ProjectedCensusFV2WidthScan.count (n-1) := by
    cases n with
    | zero => simp [ProjectedCensusFV2WidthScan.count]
    | succ n =>
      rw [← ProjectedCensusFV2SeedTime.clog,max_eq_right (by omega : 1 ≤ n+1)]
  simp only [e]
  exact thenRun (diff hm (show NatTime x (fun _ => 1) from constant _ _))
    (ProjectedCensusFV2WidthScan.measure _)

theorem scaleTime (hm : NatTime x m) : NatTime x (fun i => scale (m i)) := by
  have c (n : ℕ) : NatTime x (fun _ => n) := constant _ _
  refine ProjectedCensusFV2SeedTime.double (logTime hm)
    (mul _ _ (c 2) (plus _ _ hm (c 1))) ?_
  intro i
  by_cases h : 1 < m i
  · have t := (scale_bounds _ h).2
    unfold scale at t
    omega
  · rw [Nat.clog_of_right_le_one (by omega),pow_zero]
    omega

theorem dims (hm : NatTime x m) :
    NatTime x (fun i => size (m i)) ∧ NatTime x (fun i => 2^size (m i)) := by
  have c (n : ℕ) : NatTime x (fun _ => n) := constant _ _
  refine ⟨plus _ _ (c 4) (mul _ _ (logTime hm) (c 2)),?_⟩
  simp only [size,pow_add,pow_mul]
  exact mul _ _ (c 16) (power _ (scaleTime hm) 2)

variable {v w : (i : α) → F (m i)}

theorem zero (hm : NatTime x m) : FT x (fun i => (0 : F (m i))) :=
  ProjectedCensusFV2FieldWire.zero (dims hm).1

theorem one (hm : NatTime x m) : FT x (fun i => (1 : F (m i))) :=
  oneTime (dims hm).1

theorem add (hv : FT x v) (hw : FT x w) : FT x (fun i => v i + w i) :=
  ProjectedCensusFV2FieldWire.add (b := fun i => size (m i))
    (v := fun i => v i) (w := fun i => w i) hv hw

theorem sub (hv : FT x v) (hw : FT x w) : FT x (fun i => v i - w i) := by
  have e (i : α) : v i - w i = v i + w i := by
    have h : (1 : F (m i)) + 1 = 0 := (base (m i)).two
    have p : w i + w i = 0 := by simpa [add_mul] using congrArg (fun y => y * w i) h
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left p]
  simp only [e]
  exact add hv hw

theorem times (hm : NatTime x m) (hv : FT x v) (hw : FT x w) :
    FT x (fun i => v i * w i) :=
  product (b := fun i => size (m i)) (v := fun i => v i) (w := fun i => w i)
    (selectTime (dims hm).1 (dims hm).2) hv hw

theorem pow (hm : NatTime x m) (hv : FT x v) (hn : NatTime x n) :
    FT x (fun i => v i ^ n i) := by
  have e (i : α) (t : ℕ) : v i ^ t =
      (ProjectedCensusFV2Shift.mul (select (size (m i))) (v i))^[t]
        (ProjectedCensusFV2Shift.unit (size (m i))) := by
    induction t with
    | zero => rw [pow_zero]; rfl
    | succ t ih => rw [pow_succ',ih,Function.iterate_succ_apply']; rfl
  simp only [e]
  exact powers (b := fun i => size (m i)) (v := fun i => v i)
    (selectTime (dims hm).1 (dims hm).2) hv hn

end ProjectedCensusFV2BaseTime

#print axioms ProjectedCensusFV2BaseTime.F
#print axioms ProjectedCensusFV2BaseTime.reprF
#print axioms ProjectedCensusFV2BaseTime.logTime
#print axioms ProjectedCensusFV2BaseTime.scaleTime
#print axioms ProjectedCensusFV2BaseTime.dims
#print axioms ProjectedCensusFV2BaseTime.zero
#print axioms ProjectedCensusFV2BaseTime.one
#print axioms ProjectedCensusFV2BaseTime.add
#print axioms ProjectedCensusFV2BaseTime.sub
#print axioms ProjectedCensusFV2BaseTime.times
#print axioms ProjectedCensusFV2BaseTime.pow
