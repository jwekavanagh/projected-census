module
public import Research.Combinatorics.ProjectedCensusFV2CoverTime
public import Research.Combinatorics.ProjectedCensusFV2ExactMachine
public import Research.Combinatorics.ProjectedCensusFV2AppendixSchedule

@[expose] public section
namespace ProjectedCensusFV2ForcedMachine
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2ForcedBits
variable {s : (i : α) → Batch (t i)}
open ProjectedCensusFV2JointQuery (Input predicate instanceBits test affine)
open ProjectedCensusFV2Masks (SAT)
open ProjectedCensusFV2JointSAT (Compiler bound truth)
open ProjectedCensusFV2Search (select vectors)
open ProjectedCensusFV2SeedList (pairs code)
open ProjectedCensusFV2Bridge (coordinates Inputs answer Comparator)
open ProjectedCensusFV2Appendix (field cap cap_spec)
open ProjectedCensusFV2Masks (Excludes)
open ProjectedCensusFV2Projection (truncate)
variable {k : α → ℕ}
open ProjectedCensusFV2ForcedCover (tuple reply cover)
open ProjectedCensusFV2ModulusTime (selectTime)
open ProjectedCensusFV2EveryTime (inputs)
variable {C : α → Comparator} {p : (i : α) → Bits (t i) × Bits (t i)}
open ProjectedCensusFV2ForcedTupleTime (Prepared move)
open ProjectedCensusFV2AffineFilter (passes formula filterTime)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2ModulusTime (Points outer inner)
open ProjectedCensusFV2ForcedResponse (Responsive moveC plain tagged)
open ProjectedCensusFV2Envelope (bits factor paddedLength log_transfer padding_room threshold_schedule)
open ProjectedCensusFV2ExactMachine (ArityTime)
open ProjectedCensusFV2Short (alphabet_bound)

def request {t : ℕ} (m : ℕ) (s : Batch t) := encodeNat m ++ stream m s

def Valid (f : Word → Word) (m t : ℕ) :=
  ∀ s : Batch t, (∀ i, Fits m i.val (s i)) →
    ∃ l : List (Bits t), f (request m s) = serialize (l.map word) ∧
      l.length ≤ cap t ∧ ∀ z, Forced s z → z ∈ l

def HasCover :=
  ∃ T : ℕ → ℕ, ∃ N c : ℕ, ∃ f : Word → Word, ArityTime T ∧ Time 1 f ∧
    ∀ m ≥ N, 0 < T m ∧ T m ≤ ProjectedCensusFV2Short.bound m c ∧ Valid f m (T m)

def Schedule (R : Compiler) (C : ℕ → Comparator) (K : ℕ → ℕ) (N c : ℕ) :=
  ArityTime K ∧ Responsive encodeNat C ∧ ∀ m ≥ N, 0 < K m ∧
    8*K m ≤ ProjectedCensusFV2Short.bound m c ∧
    Excludes (fun i v => v i) (K m) (bound R m) (answer (C m))

theorem machine (R : Compiler) (C : ℕ → Comparator) (K : ℕ → ℕ) (N c : ℕ)
    (h : Schedule R C K N c) : HasCover := by
  let T := fun m => 8*K m
  have ht : ArityTime T := mul (fun _ => 8) _ (constant _ _) h.1
  let I := Σ m : {m // N ≤ m}, Batch (T m.val)
  let m := fun i : I => i.1.val
  let x := fun i : I => request (m i) i.2
  have hu := pieces m (fun i => stream (m i) i.2) (ident x)
  have ht' := thenRun hu.1 (reindex ht m)
  have e (i : I) := h.2.2 (m i) i.1.property
  have pos (i : I) : 0 < T (m i) := Nat.mul_pos (by decide) (e i).1
  have le (i : I) : K (m i) ≤ T (m i) := by unfold T; omega
  have pow := power _ (mul (fun _ => 2) _ (constant _ _)
    (plus _ (fun _ => 2) hu.1 (constant _ _))) c
  have prep : Prepared x m (T ∘ m) (K ∘ m) (fun i => i.2) :=
    ⟨hu.1,ht',thenRun hu.1 (reindex h.1 m),
      ProjectedCensusFV2SeedTime.double ht' pow (fun i => alphabet_bound _ _ _ (e i).2.1),hu.2⟩
  obtain ⟨f,t,g⟩ := ProjectedCensusFV2Totalize.extend
    (ProjectedCensusFV2CoverTime.time R prep pos le (moveC h.2.1 m hu.1))
  refine ⟨T,N,c,f,ht,t,?_⟩
  intro M big
  obtain ⟨p,b,ok⟩ := h.2.2 M big
  refine ⟨Nat.mul_pos (by decide) p,b,?_⟩
  intro s fit
  let i : I := ⟨⟨M,big⟩,s⟩
  have tm : T M ≤ M := by
    have h0 : 0 < T M := pos i
    have u := fit ⟨T M - 1,by omega⟩
    unfold Fits at u
    simp only at u
    omega
  exact ⟨_,g i,ProjectedCensusFV2ForcedCover.size R _ (pos i) p rfl (le i),
    fun _ hz => ProjectedCensusFV2ForcedCover.included R _ (pos i) p (le i) tm fit hz ok⟩

end ProjectedCensusFV2ForcedMachine

#print axioms ProjectedCensusFV2ForcedMachine.request
#print axioms ProjectedCensusFV2ForcedMachine.Valid
#print axioms ProjectedCensusFV2ForcedMachine.HasCover
#print axioms ProjectedCensusFV2ForcedMachine.Schedule
#print axioms ProjectedCensusFV2ForcedMachine.machine
