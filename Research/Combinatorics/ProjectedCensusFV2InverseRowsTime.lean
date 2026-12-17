module
public import Research.Combinatorics.ProjectedCensusFV2LookupTime

@[expose] public section
namespace ProjectedCensusFV2InverseRowsTime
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
open ProjectedCensusFV2AffineWire (rows)
open ProjectedCensusFV8G (Pair)
open ProjectedCensusFV2Inverse (lookup inverseRows)

def tag (p : ℕ) (t : Pair) := entry (rows t.1) ++ ProjectedCensusFV8G.word p t.2

def pairs (p : ℕ) (ts : List Pair) := serialize (ts.map (tag p))

theorem one (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i)
    {t : α → Pair} (ht : Poly x (fun i => tag (width (m i)) (t i))) :
    Poly x (fun i => rows (backward
      (lookup (tables (m i)) (width (m i)) (n i) (t i).1) (width (m i)) (t i).2)) := by
  let a := fun i => rows (t i).1
  let b := fun i => ProjectedCensusFV8G.word (width (m i)) (t i).2
  have h := ProjectedCensusFV2LookupTime.time hm hn le (rs := fun i => (t i).1)
    (thenRun ht (first a b))
  exact ProjectedCensusFV2ForwardTime.reverseTime hn (widthTime hm)
    (fun i => by unfold width; omega) h (thenRun ht (second a b))

theorem time (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i)
    {ts : α → List Pair} (ht : Poly x (fun i => pairs (width (m i)) (ts i))) :
    Poly x (fun i => serialize
      ((inverseRows (tables (m i)) (width (m i)) (n i) (ts i)).map rows)) := by
  let β := fun _ : α => Pair
  let enc := fun i => tag (width (m i))
  let y := inputs x (β := β) enc
  have a : Poly y (fun q => x q.1) :=
    first (fun q : Σ i, β i => x q.1) (fun q => enc q.1 q.2)
  have b : Poly y (fun q => enc q.1 q.2) :=
    second (fun q : Σ i, β i => x q.1) (fun q => enc q.1 q.2)
  simp only [inverseRows,List.map_map,Function.comp_def]
  exact ProjectedCensusFV2EncodedLoop.transform (β := β) ts enc
    (fun i t => rows (backward (lookup (tables (m i)) (width (m i)) (n i) t.1)
      (width (m i)) t.2)) ht
    (one (m := fun q : Σ i, β i => m q.1) (n := fun q => n q.1) (t := fun q => q.2)
      (thenRun a (reindex hm Sigma.fst)) (thenRun a (reindex hn Sigma.fst)) (fun q => le q.1) b)

end ProjectedCensusFV2InverseRowsTime

#print axioms ProjectedCensusFV2InverseRowsTime.tag
#print axioms ProjectedCensusFV2InverseRowsTime.pairs
#print axioms ProjectedCensusFV2InverseRowsTime.one
#print axioms ProjectedCensusFV2InverseRowsTime.time
