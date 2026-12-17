module
public import Research.Combinatorics.ProjectedCensusFV2EntryTime

@[expose] public section
namespace ProjectedCensusFV2DecoderTable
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
open ProjectedCensusFV8C (Entry)
open ProjectedCensusFV8D (indexCode)
open ProjectedCensusFV8E (buildTable buildTable_length)
open ProjectedCensusFV8B (tableLookup)
open ProjectedCensusFV2InverseRowsTime (pairs)
open ProjectedCensusFV2EntryTime (table indexTime buildEq)
open ProjectedCensusFV2Inverse (inverseRows inverses)
open ProjectedCensusFV8G (inverseTable Pair)

theorem build (hp : NatTime x p) {l : α → List (List Row)}
    (hl : Poly x (fun i => serialize ((l i).map rows))) :
    Poly x (fun i => table (buildTable (p i) 0 (l i))) := by
  let k := fun i => (l i).length
  have hk : NatTime x k := by
    simpa only [List.length_map] using ProjectedCensusFV2ListScan.length _ hl
  simp only [buildEq]
  apply ProjectedCensusFV2EncodedLoop.transform (β := fun i => Fin (k i))
    (fun i => List.finRange (k i)) (fun _ j => encodeNat j.val)
    (fun i j => entry (indexCode (p i) j.val) ++ rows ((l i).get j))
  · simpa only [enumeration] using listRange k (fun _ => encodeNat) hk (params_spec x k).1
  · have u := pos x k
    exact pair (indexTime (up k hp) u)
      (ProjectedCensusFV2EncodedLoop.access (β := fun _ => List Row)
        (fun q : Pos k => l q.1) (fun _ => rows) (fun q => q.2.val)
        (fun q => q.2.isLt) (up k hl) u)

theorem time (hm : NatTime x m) (hn : NatTime x n) (le : ∀ i, width (m i) ≤ n i)
    {ts : α → List Pair} (ht : Poly x (fun i => pairs (width (m i)) (ts i))) :
    Poly x (fun i => table (inverseTable (width (m i))
      (inverses (tables (m i)) (width (m i))) (n i) (ts i))) :=
  build (l := fun i => inverseRows (tables (m i)) (width (m i)) (n i) (ts i))
    (diff (widthTime hm) (show NatTime x (fun _ => 1) from constant _ _))
    (ProjectedCensusFV2InverseRowsTime.time hm hn le ht)

end ProjectedCensusFV2DecoderTable

#print axioms ProjectedCensusFV2DecoderTable.build
#print axioms ProjectedCensusFV2DecoderTable.time
