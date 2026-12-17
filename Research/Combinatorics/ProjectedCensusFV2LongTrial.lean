module
public import Research.Combinatorics.ProjectedCensusFV2FieldPairs

@[expose] public section
namespace ProjectedCensusFV2LongTrial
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

theorem padding (N c : ℕ) (s : Verifier) : (s.n+2)^20 ≤ common N c s := by
  unfold common base
  apply Nat.pow_le_pow_left
  omega

theorem time (hf : Time 1 f) (N c : ℕ) (h : Ready x D) (hs : Poly x (fun i => program (s i)))
    (hd : NatTime x d) (le : ∀ i, d i ≤ (s i).n) (large : ∀ i, common N c (s i) ≤ (2^(D i).val)^2) :
    Poly x (fun i => serialize (long (d i) (replies f N c (s i) (d i)) (D i).val)) := by
  have u := ProjectedCensusFV2FieldPairs.time hf N c h hs hd
  have small (i : α) : 4*cap (D i).val*d i < Fintype.card (F (D i)) / 2 := by
    rw [card]
    exact long_room _ _ _ _ ((Nat.pow_le_pow_left (Nat.add_le_add_right (le i) 2) 20).trans
      (padding N c (s i))) (large i) ((ProjectedCensusFV2Appendix.cap_spec _ _).mp le_rfl)
  refine agree (ProjectedCensusFV2RecoverTime.time h (capTime h) hd
    (P := fun i => allPoints f N c (s i) (d i) (D i)) u
    (fun _ => ProjectedCensusFV2FieldPairs.size _ _ _ _ _ _) small) ?_
  intro i
  simp only [long,(D i).property,↓reduceDIte]
  rfl

theorem alphabet (c : ℕ) (hm : NatTime x m) (ht : NatTime x t)
    (le : ∀ i, t i ≤ bound (m i) c) : NatTime x (fun i => 2^t i) :=
  ProjectedCensusFV2SeedTime.double ht
    (power _ (mul _ _ (constTime _ 2) (plus _ _ hm (constTime _ 2))) c)
    (fun i => alphabet_bound _ _ _ (le i))

end ProjectedCensusFV2LongTrial

#print axioms ProjectedCensusFV2LongTrial.padding
#print axioms ProjectedCensusFV2LongTrial.time
#print axioms ProjectedCensusFV2LongTrial.alphabet
