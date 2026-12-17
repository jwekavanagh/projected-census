module
public import Research.Combinatorics.ProjectedCensusFV2RecoverTime

@[expose] public section
namespace ProjectedCensusFV2FieldPairs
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

def allPoints (f : Word → Word) (N c : ℕ) (s : Verifier) (d : ℕ) (D : Dim) :
    List (F D × F D) :=
  pairs (2^D.val) (cap D.val) (field D.val D.property).index (replies f N c s d D.val D.property)

theorem size (f : Word → Word) (N c : ℕ) (s : Verifier) (d : ℕ) (D : Dim) :
    (allPoints f N c s d D).length ≤ Fintype.card (F D)*cap D.val := by
  rw [card]
  exact (ProjectedCensusFV2Long.pairs_spec _ _ _ _).1

theorem row (hf : Time 1 f) (N c : ℕ) (h : Ready x D) (hs : Poly x (fun i => program (s i)))
    (hd : NatTime x d) (ha : FT x a) :
    Poly x (fun i => serialize (((replies f N c (s i) (d i) (D i).val (D i).property (a i)).take
      (cap (D i).val)).map (fun y => point (D := D i) (a i,y)))) := by
  let l := fun i => replies f N c (s i) (d i) (D i).val (D i).property (a i)
  have v := ProjectedCensusFV2PointCover.time hf N c hs h.1 h.2 hd (a := fun i => raw (a i)) ha
  have u := ProjectedCensusFV2PrefixSlice.takeList v (capTime h)
  apply ProjectedCensusFV2EncodedLoop.transform (β := fun i => F (D i))
    (fun i => (l i).take (cap (D i).val)) (fun _ => code) _
  · simp only [← List.map_take] at u
    exact u
  let r := fun i : Σ i, F (D i) => i.1
  let y := fun i : Σ i, F (D i) => code i.2
  exact pair (thenRun (first (x ∘ r) y) (reindex ha r)) (second (x ∘ r) y)

theorem time (hf : Time 1 f) (N c : ℕ) (h : Ready x D) (hs : Poly x (fun i => program (s i)))
    (hd : NatTime x d) :
    Poly x (fun i => points (allPoints f N c (s i) (d i) (D i))) := by
  have e (D : Dim) : List.ofFn (field D.val D.property).index = elements D :=
    ProjectedCensusFV2SeedList.order_eq _
  simp only [points,allPoints,pairs,List.map_flatMap,List.map_map,Function.comp_def]
  apply ProjectedCensusFV2EncodedLoop.expand (β := fun i => F (D i))
    (fun i => List.ofFn (field (D i).val (D i).property).index) (fun _ => code) _
  · refine agree (ProjectedCensusFV2CubeTime.build h.1 h.2) ?_
    intro i
    exact congrArg (fun l : List (F (D i)) => serialize (l.map code)) (e (D i)).symm
  let r := fun i : Σ i, F (D i) => i.1
  let y := fun i : Σ i, F (D i) => code i.2
  have u := first (x ∘ r) y
  exact row hf N c (move h r u) (s := s ∘ r) (thenRun u (reindex hs r))
    (thenRun u (reindex hd r)) (a := fun i => i.2) (second (x ∘ r) y)

end ProjectedCensusFV2FieldPairs

#print axioms ProjectedCensusFV2FieldPairs.allPoints
#print axioms ProjectedCensusFV2FieldPairs.size
#print axioms ProjectedCensusFV2FieldPairs.row
#print axioms ProjectedCensusFV2FieldPairs.time
