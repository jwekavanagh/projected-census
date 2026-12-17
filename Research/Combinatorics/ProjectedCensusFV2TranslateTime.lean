module
public import Research.Combinatorics.ProjectedCensusFV2DenseTime

@[expose] public section
namespace ProjectedCensusFV2TranslateTime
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

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) (hc : FT x c) (hn : NatTime x n) (hm : NatTime x m) :
    FT x (fun i => translate (k i) (A i) (c i) (n i) (m i)) := by
  let l := fun i => k i+1
  let r := fun i : Index l => i.val.1
  have p := params_spec x l
  have g := move h r p.2
  simp only [translate,← Fin.sum_univ_eq_sum_range]
  apply sum h (inc hk)
  exact times g (read g (lift hk) (lift hb) (transport r p.2 ha) p.1 (lift hm))
    (times g (pow g (a := fun i => c (r i)) (lift hc) (diff p.1 (lift hn)))
      (ProjectedCensusFV2PascalTime.time g p.1 (lift hn)))

theorem moved (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) (hc : FT x c) :
    DT x k (fun i => b i+k i) (fun i => ProjectedCensusFV2RootTable.pack (k i) (b i+k i)
      (ProjectedCensusFV2RootTable.move (k i) (A i) (c i))) := by
  apply construct hk (plus _ _ hb hk)
  intro β r y n m hy hn hm
  have g := move h r hy
  have a := time g (thenRun hy (reindex hk r)) (thenRun hy (reindex hb r))
    (transport r hy ha) (c := fun i => c (r i)) (thenRun hy (reindex hc r)) hn (diff hm hn)
  simpa only [FT,decide_eq_true_eq,ProjectedCensusFV2RootTable.move] using
    choose (leTime hn hm) a (zero g)

end ProjectedCensusFV2TranslateTime

#print axioms ProjectedCensusFV2TranslateTime.time
#print axioms ProjectedCensusFV2TranslateTime.moved
