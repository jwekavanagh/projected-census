module
public import Research.Combinatorics.ProjectedCensusFV2GaussTime

@[expose] public section
namespace ProjectedCensusFV2FormTime
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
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
open Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2EveryTime (inputs)
variable {n : α → ℕ} {M N : (i : α) → Mat (n i) (n i)}
variable {a b c : (i : α) → Fin (n i)}
open ProjectedCensusFV2MatrixTime (MT IT wire assemble getRow cell unitTime enumeration)
open ProjectedCensusFV2Gauss (form response)
open ProjectedCensusFV2FourTime (coord)
variable {u v : (i : α) → Vec (n i)}

abbrev VT (x : α → Word) {n : α → ℕ} (u : (i : α) → Vec (n i)) :=
  Poly x (fun i => List.ofFn (u i))

theorem dotTime (hn : NatTime x n) (hu : VT x u) (hv : VT x v) :
    BitTime x (fun i => form (u i) (v i)) := by
  let st := fun i k => [dot k (extend (u i)) (extend (v i))]
  apply iterate n st _ hn (constant _ [false]) (constant _ [false])
  · intro i t _
    simp [st]
  · obtain ⟨a,b⟩ := fields x n st
    have e (w : (i : α) → Vec (n i)) (hw : VT x w) :=
      coord (n := fun p : Index n => n p.val.1) (z := fun p => w p.val.1)
        (context hw) a
    exact logic (· != ·) (fun p => dot p.val.2 (extend (u p.val.1)) (extend (v p.val.1)))
      _ b (logic (· && ·) _ _ (e u hu) (e v hv))

theorem action (hn : NatTime x n) (h : MT x M) (hv : VT x v) :
    VT x (fun i => matVec (M i) (v i)) := by
  apply tab _ _ hn
  exact dotTime (n := fun p : Index n => n p.val.1)
    (u := fun p => M p.val.1 ⟨p.val.2,p.property⟩) (v := fun p => v p.val.1)
    (lift hn) (getRow (M := fun p : Index n => M p.val.1)
      (a := fun p => ⟨p.val.2,p.property⟩) (lift h) (params_spec x n).1) (lift hv)

theorem test (hn : NatTime x n) (h : MT x M) (hu : VT x u) (ha : IT x a) :
    BitTime x (fun i => response (M i) (u i) (identity (n i) (a i))) :=
  dotTime hn hu (action hn (ProjectedCensusFV2GaussTime.inverse hn h)
    (ProjectedCensusFV2PackedRow.basis hn ha))

end ProjectedCensusFV2FormTime

#print axioms ProjectedCensusFV2FormTime.dotTime
#print axioms ProjectedCensusFV2FormTime.action
#print axioms ProjectedCensusFV2FormTime.test
