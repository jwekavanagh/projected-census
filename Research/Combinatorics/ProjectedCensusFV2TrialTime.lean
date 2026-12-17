module
public import Research.Combinatorics.ProjectedCensusFV2LongTrial

@[expose] public section
namespace ProjectedCensusFV2TrialTime
open ProjectedCensusFV2Triple hiding index
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer hiding Table
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly hiding carry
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
open ProjectedCensusFV2FieldWire (word FieldTime)

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2Appendix (field cap)
open ProjectedCensusFV2ModulusTime (selectTime)
open ProjectedCensusFV2IterationData (iterate fields context inputAt)
open ProjectedCensusFV2ForcedTupleTime (list)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2StepCases (splitTime)
variable {n k d : α → ℕ}
open ProjectedCensusFV2LongField (Dim F raw code FT Ready move zero one add sub times pow)
variable {D : α → Dim} {a c : (i : α) → F (D i)}
open ProjectedCensusFV2LongOperations (same choose divide sum elements)
open ProjectedCensusFV2MatrixTime (IT)

open ProjectedCensusFV2WordArray (array build space arraySize spaceTime constTime inc carry)
open ProjectedCensusFV2GridTime (Cell Grid LTm coords loc matrix make access)
open ProjectedCensusFV2RootTable (Table Models translate columns orderX child reduce)
open ProjectedCensusFV2EquationStep (agree)
variable {A : (i : α) → Table (F (D i))}
open ProjectedCensusFV2DenseTime (DT dense transport read construct)
open ProjectedCensusFV2RootSearch (test leaf)
open ProjectedCensusFV2SolveTime (point points)
open ProjectedCensusFV2Long (table table_spec pairs recover long_room)
open ProjectedCensusFV2Interpolation (outer outer_ne powers interpolate long_interpolation)
open ProjectedCensusFV2RowTime (VT)
open ProjectedCensusFV2LongField (card)
variable {P : (i : α) → List (F (D i) × F (D i))}
open ProjectedCensusFV2PointCover (replies)
open ProjectedCensusFV2SideRoom (base common)
open ProjectedCensusFV2ShortenTime (program)
open ProjectedCensusFV2RecoverTime (capTime)
variable {s : α → Verifier} {f : Word → Word}
open ProjectedCensusFV2FieldPairs (allPoints)
open ProjectedCensusFV2Short (trial sweep bound alphabet_bound)
open ProjectedCensusFV2GroupCover (oracle)
open ProjectedCensusFV2Appendix (long enumerate limit)
open ProjectedCensusFV2PacketTime (commonTime)

def attempt (f : Word → Word) (N c : ℕ) (s : Verifier) (d t : ℕ) :=
  trial (common N c s) s.n d (acceptB s.n s.o s.gs) (oracle f N c s)
    (long d (replies f N c s d)) t

theorem time (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (hd : NatTime x d) (le : ∀ i, d i ≤ (s i).n) (ht : NatTime x t)
    (pos : ∀ i, 0 < t i) (upper : ∀ i, t i ≤ bound (common N c (s i)) c) :
    Poly x (fun i => serialize (attempt f N c (s i) (d i) (t i))) := by
  have hm := commonTime N c hs
  have u := ProjectedCensusFV2LongTrial.alphabet c hm ht upper
  let B := fun i => common N c (s i) ≤ (2^t i)^2
  apply splitTime (P := B) (leTime hm (power _ u 2))
  · let r := fun i : Subtype B => i.val
    let D := fun i : Subtype B => (⟨t (r i),pos _⟩ : Dim)
    have h : Ready (x ∘ r) D := ⟨reindex ht r,reindex u r⟩
    refine agree (ProjectedCensusFV2LongTrial.time hf N c h (s := s ∘ r)
      (reindex hs r) (reindex hd r) (fun _ => le _) (fun i => i.property)) ?_
    intro i
    simp only [Function.comp_apply,attempt,trial,if_neg (not_lt.mpr i.property),D,r]
  let r := fun i : {i // ¬ B i} => i.val
  refine agree (ProjectedCensusFV2PivotalTime.time hf N c (s := s ∘ r)
    (reindex hs r) (reindex ht r) (fun _ => pos _) (reindex u r) (reindex hd r)) ?_
  intro i
  simp only [Function.comp_apply,attempt,trial,if_pos (lt_of_not_ge i.property),r]
  rfl

theorem count (c : ℕ) (hm : NatTime x m) : NatTime x (fun i => bound (m i) c) :=
  mul _ _ (thenRun hm (ProjectedCensusFV2WidthScan.width m)) (constTime _ c)

theorem cutoff (c : ℕ) (hm : NatTime x m) : NatTime x (fun i => limit (m i) c) :=
  plus _ _ (constTime _ 1) (mul _ _ (constTime _ 4)
    (power _ (mul _ _ (constTime _ 2) (plus _ _ hm (constTime _ 2))) c))

end ProjectedCensusFV2TrialTime

#print axioms ProjectedCensusFV2TrialTime.attempt
#print axioms ProjectedCensusFV2TrialTime.time
#print axioms ProjectedCensusFV2TrialTime.count
#print axioms ProjectedCensusFV2TrialTime.cutoff
