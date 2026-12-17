module
public import Research.Combinatorics.ProjectedCensusFV2InverseRowsTime

@[expose] public section
namespace ProjectedCensusFV2EntryTime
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

def item (a : Entry) := entry a.code ++ rows a.rows
def table (l : List Entry) := serialize (l.map item)

theorem backwards {w : α → Word} (hw : Poly x w) :
    Poly x (fun i => (w i).reverse) := by
  let k := fun i => (w i).length
  have hk : NatTime x k := thenRun hw (ProjectedCensusFV2UnaryMath.length _)
  let f := fun i (a : Fin (k i)) => (w i)[k i - 1 - a.val]'(by
    have := a.isLt; unfold k at *; omega)
  have e (i : α) : (w i).reverse = List.ofFn (f i) := by
    apply List.ext_getElem
    · simp [k]
    intro j h g
    rw [List.getElem_reverse,List.getElem_ofFn]
  simp only [e]
  apply tab k f hk
  have d := diff (diff (lift (n := k) hk) (show NatTime _ (fun _ => 1) from constant _ _))
    (params_spec x k).1
  have eq (a : Index k) :
      ((w a.val.1)[k a.val.1 - 1 - a.val.2]?).getD false =
        f a.val.1 ⟨a.val.2,a.property⟩ := by
    rw [List.getElem?_eq_getElem (by have := a.property; unfold k at *; omega)]
    rfl
  simpa only [eq] using ProjectedCensusFV2BitTab.read (lift hw) d

theorem indexTime (hp : NatTime x p) (hj : NatTime x j) :
    Poly x (fun i => indexCode (p i) (j i)) := by
  simpa only [ProjectedCensusFV8G.word,List.reverse_reverse] using
    backwards (ProjectedCensusFV2BinaryInteger.binary hj hp)

theorem nth {β : Type} (l : List β) (i : ℕ) : tableLookup l i = l[i]? := by
  induction l generalizing i with
  | nil => cases i <;> rfl
  | cons a l ih => cases i <;> simp [tableLookup,ih]

theorem buildEq (b : ℕ) (l : List (List Row)) :
    table (buildTable b 0 l) = serialize ((List.finRange l.length).map
      (fun i => entry (indexCode b i.val) ++ rows (l.get i))) := by
  unfold table
  congr 1
  apply List.ext_getElem
  · simp [buildTable_length]
  intro j h t
  have lt : j < l.length := by simpa using t
  have u := ProjectedCensusFV8E.buildTable_lookup b 0 j l l[j]
    (by rw [nth,List.getElem?_eq_getElem lt])
  rw [nth,List.getElem?_eq_getElem (by simpa [buildTable_length] using lt)] at u
  simp only [List.getElem_map,Option.some.inj u,List.getElem_finRange,Nat.zero_add,item]
  rfl

end ProjectedCensusFV2EntryTime

#print axioms ProjectedCensusFV2EntryTime.item
#print axioms ProjectedCensusFV2EntryTime.table
#print axioms ProjectedCensusFV2EntryTime.backwards
#print axioms ProjectedCensusFV2EntryTime.indexTime
#print axioms ProjectedCensusFV2EntryTime.nth
#print axioms ProjectedCensusFV2EntryTime.buildEq
