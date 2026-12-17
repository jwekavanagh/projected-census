module
public import Research.Combinatorics.ProjectedCensusFV2TrialTime

@[expose] public section
namespace ProjectedCensusFV2SweepTime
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

open ProjectedCensusFV2TrialTime (attempt cutoff)

def portion (f : Word → Word) (N c : ℕ) (s : Verifier) (d j : ℕ) :=
  ((attempt f N c s d (j+1)).take (limit (common N c s) c)).filter fun w => decide (w.length = d)

theorem portionTime (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (hd : NatTime x d) (le : ∀ i, d i ≤ (s i).n) (hj : NatTime x j)
    (upper : ∀ i, j i < bound (common N c (s i)) c) :
    Poly x (fun i => serialize (portion f N c (s i) (d i) (j i))) := by
  have t := ProjectedCensusFV2TrialTime.time hf N c hs hd le (inc hj) (fun _ => Nat.succ_pos _) upper
  apply filtered _ _ (ProjectedCensusFV2PrefixSlice.takeList t (cutoff c (commonTime N c hs)))
  exact equal _ _ (thenRun (element x) (ProjectedCensusFV2UnaryMath.length _)) (environment hd)

def algorithm (f : Word → Word) (N c : ℕ) :=
  enumerate (common N c) c (oracle f N c) (replies f N c)

theorem time (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (hd : NatTime x d) (le : ∀ i, d i ≤ (s i).n) :
    Poly x (fun i => serialize (algorithm f N c (s i) (d i))) := by
  let n := fun i => bound (common N c (s i)) c
  let r := fun a : Index n => a.val.1
  have hn := ProjectedCensusFV2TrialTime.count c (commonTime N c hs)
  have u := portionTime hf N c (s := s ∘ r) (lift hs) (lift hd) (fun _ => le _)
    (params_spec x n).1 (fun a => a.property)
  have y := generate n (fun i j => data (portion f N c (s i) (d i) j)) hn (strip _ u)
  apply pack
  refine agree y ?_
  intro i
  simp only [ProjectedCensusFV2RangeLoop.row,data,algorithm,enumerate,sweep,List.flatMap_assoc]
  rfl

end ProjectedCensusFV2SweepTime

#print axioms ProjectedCensusFV2SweepTime.portion
#print axioms ProjectedCensusFV2SweepTime.portionTime
#print axioms ProjectedCensusFV2SweepTime.algorithm
#print axioms ProjectedCensusFV2SweepTime.time
