module
public import Research.Combinatorics.ProjectedCensusFV2RowTime

@[expose] public section
namespace ProjectedCensusFV2EliminateTime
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

theorem initial (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b) :
    BT (D := D) (k := k) (b := b) x (fun _ => basis) := by
  unfold BT table vector
  apply make hk hb
  intro β r y j hy hj
  apply make (thenRun hy (reindex hk r)) (thenRun hy (reindex hb r))
  intro γ z w l hw hl
  have g := move (move h r hy) z hw
  simpa only [FT,basis,decide_eq_true_eq,Function.comp_apply] using choose (ProjectedCensusFV2GridTime.eq (p := fun i => j (z i))
    (thenRun hw (reindex hj z)) hl) (one g) (zero g)

theorem vectorUpdate (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    {v : (i : α) → Coeff (D i) (k i) (b i)} (hu : VT x u) (hv : VT x v) (ha : FT x a) :
    VT x (fun i j => u i j - a i * v i j) := by
  unfold VT vector
  apply make hk hb
  intro β r y j hy hj
  exact sub (entryTime (u := fun i => u (r i)) (thenRun hy (reindex hu r)) hj)
    (times (move h r hy) (a := fun i => a (r i)) (thenRun hy (reindex ha r))
      (entryTime (u := fun i => v (r i)) (thenRun hy (reindex hv r)) hj))

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : FT x a) (hc : FT x c) (ht : BT x B) (hp : LTm x p) :
    BT x (fun i => eliminate (functional (b i) (a i) (c i)) (B i) (p i)) := by
  have v := vectorTime ht hp
  have d := ProjectedCensusFV2RowTime.time h hk hb ha hc v
  unfold BT table
  apply make hk hb
  intro β r y j hy hj
  have g := move h r hy
  have u := vectorTime (B := fun i => B (r i)) (thenRun hy (reindex ht r)) hj
  have k' := thenRun hy (reindex hk r)
  have b' := thenRun hy (reindex hb r)
  have n := ProjectedCensusFV2RowTime.time g k' b' (a := fun i => a (r i)) (c := fun i => c (r i))
    (thenRun hy (reindex ha r)) (thenRun hy (reindex hc r)) u
  exact vectorUpdate g k' b' u (v := fun i => B (r i) (p (r i))) (thenRun hy (reindex v r))
    (divide g n (c := fun i => functional _ (a (r i)) (c (r i)) (B (r i) (p (r i))))
      (thenRun hy (reindex d r)))

end ProjectedCensusFV2EliminateTime

#print axioms ProjectedCensusFV2EliminateTime.initial
#print axioms ProjectedCensusFV2EliminateTime.vectorUpdate
#print axioms ProjectedCensusFV2EliminateTime.time
