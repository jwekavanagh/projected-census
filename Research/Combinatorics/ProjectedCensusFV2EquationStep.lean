module
public import Research.Combinatorics.ProjectedCensusFV2EquationPivot

@[expose] public section
namespace ProjectedCensusFV2EquationStep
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
open ProjectedCensusFV2RangeLoop (Index params generate)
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
open ProjectedCensusFV2Kernel (basis solve eliminate solution)
open ProjectedCensusFV2Interpolation (row powers interpolate)
variable {p r : (i : α) → Cell (k i) (b i)}
open ProjectedCensusFV2RowTime (Coeff Basis VT BT vector table entryTime vectorTime functional)
variable {u : (i : α) → Coeff (D i) (k i) (b i)} {B : (i : α) → Basis (D i) (k i) (b i)}
open ProjectedCensusFV2AffineFilter (filterTime)
variable {J : (i : α) → List (Cell (k i) (b i))}
open ProjectedCensusFV2PivotList (AT order active)
open ProjectedCensusFV2EquationPivot (pivot start)

abbrev Data (D : Dim) (k b : ℕ) := List (Cell k b) × Basis D k b

def wire {D : Dim} {k b : ℕ} (s : Data D k b) := entry (active s.1) ++ table s.2

def next {D : Dim} {k b : ℕ} (s : Data D k b) (p : F D × F D) : Data D k b :=
  match pivot p.1 p.2 s.1 s.2 with
  | none => s
  | some i => (s.1.erase i,eliminate (functional b p.1 p.2) s.2 i)

def Good {D : Dim} {k b : ℕ} (s : Data D k b) := s.1.Nodup ∧ s.1.length ≤ k*b

theorem preserves {D : Dim} {k b : ℕ} (s : Data D k b) (p : F D × F D) (h : Good s) :
    Good (next s p) := by
  unfold next
  split
  · exact h
  · exact ⟨h.1.erase _,List.erase_sublist.length_le.trans h.2⟩

variable {S : (i : α) → Data (D i) (k i) (b i)}

theorem agree {y z : α → Word} (h : Poly x y) (e : ∀ i, y i = z i) : Poly x z :=
  funext e ▸ h

theorem unpack (hs : Poly x (fun i => wire (S i))) :
    AT x (fun i => (S i).1) ∧ BT x (fun i => (S i).2) :=
  ⟨thenRun hs (first (fun i => active (S i).1) (fun i => table (S i).2)),
    thenRun hs (second (fun i => active (S i).1) (fun i => table (S i).2))⟩

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (pk : ∀ i, 0 < k i) (pb : ∀ i, 0 < b i)
    (ha : FT x a) (hc : FT x c) (hs : Poly x (fun i => wire (S i))) (good : ∀ i, Good (S i)) :
    Poly x (fun i => wire (next (S i) (a i,c i))) := by
  obtain ⟨hj,ht⟩ := unpack hs
  obtain ⟨noneTime,hp⟩ := ProjectedCensusFV2EquationPivot.time h hk hb pk pb ha hc hj ht
  have u := pair (ProjectedCensusFV2PivotList.erase hj (fun i => (good i).1) hp)
    (ProjectedCensusFV2EliminateTime.time h hk hb ha hc ht hp)
  have e := conditional noneTime hs u
  refine agree e ?_
  intro i
  simp only [next,decide_eq_true_eq]
  split
  next g => simp only [g]
  next g =>
    obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp g
    simp only [hj,Option.getD_some,wire]

end ProjectedCensusFV2EquationStep

#print axioms ProjectedCensusFV2EquationStep.wire
#print axioms ProjectedCensusFV2EquationStep.next
#print axioms ProjectedCensusFV2EquationStep.Good
#print axioms ProjectedCensusFV2EquationStep.preserves
#print axioms ProjectedCensusFV2EquationStep.agree
#print axioms ProjectedCensusFV2EquationStep.unpack
#print axioms ProjectedCensusFV2EquationStep.time
