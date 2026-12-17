module
public import Research.Combinatorics.ProjectedCensusFV2SolveTime

@[expose] public section
namespace ProjectedCensusFV2InterpolateTime
open ProjectedCensusFV2Triple hiding index step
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
open ProjectedCensusFV2EquationStep (Data Good wire preserves agree unpack)
variable {S : (i : α) → Data (D i) (k i) (b i)}
variable {P : (i : α) → List (F (D i) × F (D i))}
open ProjectedCensusFV2EquationLoop (seed output state good budget bound solution_eq)

open ProjectedCensusFV2SolveTime (points run)

theorem extract (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (pk : ∀ i, 0 < k i) (pb : ∀ i, 0 < b i)
    (hs : Poly x (fun i => wire (S i))) : VT x (fun i => output (S i)) := by
  obtain ⟨hj,ht⟩ := unpack hs
  have f := ProjectedCensusFV2EveryTime.choose (fun i => (S i).1) (fun _ => loc)
    (fun _ _ => true) (fun i => start (pk i) (pb i)) hj
    (constant _ [true]) (constant _ (encodeNat 0 ++ encodeNat 0))
  have e := ProjectedCensusFV2EveryTime.all (fun i => (S i).1) (fun _ => loc)
    (fun _ _ => false) hj (constant _ [false])
  have z : VT (D := D) (k := k) (b := b) x (fun _ _ => 0) := by
    unfold VT vector
    apply make hk hb
    intro β r y j hy _
    exact zero (move h r hy)
  refine agree (conditional e z (vectorTime ht f)) ?_
  intro i
  simp only [output]
  cases (S i).1 <;> rfl

theorem time (h : Ready x D) (hn : NatTime x n) (hb : NatTime x b)
    (pb : ∀ i, 0 < b i) (hp : Poly x (fun i => points (P i))) :
    VT x (fun i => interpolate (b i) ((P i).map (powers (n i)))) := by
  have hk := inc (mul _ _ (constTime x 4) hn)
  have pk : ∀ i, 0 < 4*n i+1 := fun _ => Nat.succ_pos _
  refine agree (extract h hk hb pk pb (run h hk hb pk pb hp)) ?_
  intro i
  simp only [interpolate,List.map_map]
  exact congrArg vector (solution_eq _ _ (P i)).symm

end ProjectedCensusFV2InterpolateTime

#print axioms ProjectedCensusFV2InterpolateTime.extract
#print axioms ProjectedCensusFV2InterpolateTime.time
