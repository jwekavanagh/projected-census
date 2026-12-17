module
public import Research.Combinatorics.ProjectedCensusFV2EquationLoop

@[expose] public section
namespace ProjectedCensusFV2SolveTime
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

def point {D : Dim} (p : F D × F D) := entry (code p.1) ++ code p.2

def points {D : Dim} (P : List (F D × F D)) := serialize (P.map point)

theorem capacity (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b) :
    NatTime x (fun i => budget (D i).val (k i) (b i)) := by
  have a := spaceTime (mul _ _ hk hb) (plus _ _ (plus _ _ hk hb) (constTime _ 2))
  have v := spaceTime hk (spaceTime hb h.1)
  exact plus _ _ (inc (mul _ _ (constTime _ 2) a)) (spaceTime hk (spaceTime hb v))

theorem run (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (pk : ∀ i, 0 < k i) (pb : ∀ i, 0 < b i) (hp : Poly x (fun i => points (P i))) :
    Poly x (fun i => wire (state (k i) (b i) (P i) (P i).length)) := by
  let n := fun i => (P i).length
  let r := fun a : Index n => a.val.1
  let s := fun i j => wire (state (k i) (b i) (P i) j)
  have start : Poly x (fun i => s i 0) :=
    pair (ProjectedCensusFV2PivotList.initial hk hb pb)
      (ProjectedCensusFV2EliminateTime.initial h hk hb)
  have hn : NatTime x n := by
    simpa only [List.length_map] using ProjectedCensusFV2ListScan.length (fun i => (P i).map point) hp
  apply iterate n s _ hn start (capacity h hk hb)
  · intro i j _
    exact (bound _ (good _ _ _ _)).trans (by simp [encodeNat])
  have u := fields x n s
  have ctx := context (s := s) (n := n) (ident x)
  let p := fun a : Index n => (P (r a))[a.val.2]'a.property
  have pt := ProjectedCensusFV2EncodedLoop.access (β := fun a : Index n => F (D (r a)) × F (D (r a)))
    (fun a => P (r a)) (fun _ => point) (fun a => a.val.2) (fun a => a.property) (context hp) u.1
  let a := fun i => code (p i).1
  let c := fun i => code (p i).2
  simp only [s,fun i : Index n => ProjectedCensusFV2EquationLoop.step
    (k i.val.1) (b i.val.1) (P i.val.1) i.val.2 i.property]
  exact ProjectedCensusFV2EquationStep.time (move h r ctx) (context hk) (context hb)
    (fun i => pk (r i)) (fun i => pb (r i)) (a := fun i => (p i).1) (c := fun i => (p i).2)
    (thenRun pt (first a c)) (thenRun pt (second a c))
    (S := fun i => state (k (r i)) (b (r i)) (P (r i)) i.val.2) u.2 (fun _ => good _ _ _ _)

end ProjectedCensusFV2SolveTime

#print axioms ProjectedCensusFV2SolveTime.point
#print axioms ProjectedCensusFV2SolveTime.points
#print axioms ProjectedCensusFV2SolveTime.capacity
#print axioms ProjectedCensusFV2SolveTime.run
