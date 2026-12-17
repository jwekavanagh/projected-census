module
public import Research.Combinatorics.ProjectedCensusFV2OrderTime

@[expose] public section
namespace ProjectedCensusFV2ChildTime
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

theorem normalized (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) : DT x k b (fun i => reduce (k i) (b i) (A i)) := by
  have o := ProjectedCensusFV2OrderTime.time h hk hb ha
  unfold reduce
  apply construct hk hb (A := fun i n m => A i n (m+orderX (k i) (b i) (A i)))
  intro β r y n m hy hn hm
  exact read (move h r hy) (thenRun hy (reindex hk r)) (thenRun hy (reindex hb r))
    (transport r hy ha) hn (plus _ _ hm (thenRun hy (reindex o r)))

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) (hc : FT x c) :
    DT x k (fun i => b i+k i) (fun i => child (k i) (b i) (A i) (c i)) :=
  normalized h hk (plus _ _ hb hk) (ProjectedCensusFV2TranslateTime.moved h hk hb ha hc)

theorem check (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) (u : Bool) :
    BitTime x (fun i => decide (test (k i) (A i) u = 0)) := by
  have g : FT (D := D) x (fun i => ProjectedCensusFV2RootSearch.digit (F (D i)) u) := by
    cases u
    · exact zero h
    · exact one h
  exact same (ProjectedCensusFV2TranslateTime.time h hk hb ha g (constTime _ 0) (constTime _ 0))
    (zero h)

theorem stop (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) : BitTime x (fun i => leaf (b i) (A i)) := by
  unfold leaf
  apply ProjectedCensusFV2EveryTime.range _ _ (inc hb)
  let r := fun i : Index (fun i => b i+1) => i.val.1
  have p := params_spec x (fun i => b i+1)
  have g := move h r p.2
  refine agree (same
    (read g (lift hk) (lift hb) (transport r p.2 ha) (constTime _ 0) p.1) (zero g)) ?_
  intro i
  congr 1

end ProjectedCensusFV2ChildTime

#print axioms ProjectedCensusFV2ChildTime.normalized
#print axioms ProjectedCensusFV2ChildTime.time
#print axioms ProjectedCensusFV2ChildTime.check
#print axioms ProjectedCensusFV2ChildTime.stop
