module
public import Research.Combinatorics.ProjectedCensusFV2ForwardTime

@[expose] public section
namespace ProjectedCensusFV2LookupTime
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
open ProjectedCensusFV2Gauss (form response replaceRow insertRow complete)
open ProjectedCensusFV2FormTime (VT test action)
open ProjectedCensusFV2PivotScan (Pos env pos up found)
open ProjectedCensusFV2MatrixOps (same selectRow swapTime)
variable {u : (i : α) → Vec (n i)}
open ProjectedCensusFV2RawTime (widthTime)
open ProjectedCensusFV2Uniform (tables)
open ProjectedCensusFV2Inverse (matrices width count scale)
open ProjectedCensusFV2MatrixFamily (bank completed paired)
open ProjectedCensusFV2Gauss (headVec project)
variable {m j : α → ℕ}
open ProjectedCensusFV8C (Row zeroRow)
open ProjectedCensusFV8 (readWire)
open ProjectedCensusFV2Inverse (affine forward backward)
open ProjectedCensusFV2ConvolutionTime (diff)
variable {p : α → ℕ} {r : α → Row} {label : α → Word}
open ProjectedCensusFV2AffineWire (code rows rows_inj)
open ProjectedCensusFV2MatrixFamily (Item onMatrix current liftMatrix completed)
open ProjectedCensusFV2Inverse (lookup key key_injective family)
variable {rs : α → List Row}

theorem keys (hr : Poly x (fun i => rows (rs i))) {ts : α → List Row}
    (ht : Poly x (fun i => rows (ts i))) :
    BitTime x (fun i => decide (key (rs i) = key (ts i))) := by
  have u := thenRun (pair hr ht) (ProjectedCensusFV2WordTest.eq _ _)
  have e (i : α) : decide (rows (rs i) = rows (ts i)) = decide (key (rs i) = key (ts i)) := by
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,rows_inj.eq_iff,key_injective.eq_iff]
  simp only [e] at u
  exact u

theorem projections (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i) :
    Poly x (fun i => serialize ((family (tables (m i)) (width (m i)) (n i)).map rows)) := by
  simp only [family,List.map_map,Function.comp_def]
  exact ProjectedCensusFV2EncodedLoop.transform (β := fun i => Mat (n i) (n i))
    (fun i => matrices (tables (m i)) (width (m i)) (n i)) (fun _ => wire)
    (fun i A => rows (forward A (width (m i)))) (completed hm hn le)
    (ProjectedCensusFV2ForwardTime.time (liftMatrix n hn)
      (liftMatrix n (widthTime hm)) (fun a : Item n => le a.1) (current x n))

theorem time (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i)
    (hr : Poly x (fun i => rows (rs i))) :
    MT x (fun i => lookup (tables (m i)) (width (m i)) (n i) (rs i)) := by
  apply ProjectedCensusFV2EveryTime.choose (β := fun i => Mat (n i) (n i))
    (fun i => matrices (tables (m i)) (width (m i)) (n i)) (fun _ => wire)
    (fun i A => decide (key (forward A (width (m i))) = key (rs i)))
    (fun i => identity (n i)) (completed hm hn le) _ (unitTime hn)
  exact keys (rs := fun a : Item n => forward a.2 (width (m a.1)))
    (ts := fun a => rs a.1) (ProjectedCensusFV2ForwardTime.time (liftMatrix n hn)
      (liftMatrix n (widthTime hm)) (fun a : Item n => le a.1) (current x n)) (liftMatrix n hr)

end ProjectedCensusFV2LookupTime

#print axioms ProjectedCensusFV2LookupTime.keys
#print axioms ProjectedCensusFV2LookupTime.projections
#print axioms ProjectedCensusFV2LookupTime.time
