module
public import Research.Combinatorics.ProjectedCensusFV2SortedGrow
public import Research.Combinatorics.ProjectedCensusFV2WordTest

@[expose] public section
namespace ProjectedCensusFV2PruneTime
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
open ProjectedCensusFV2E (Reply prune grow decode mem_prune decode_width)
open ProjectedCensusFV2Search (Bits)
open ProjectedCensusFV2FieldWire (FieldTime word)
open ProjectedCensusFV2Exact (dimension dimension_bounds)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Explicit (parameters)
open ProjectedCensusFV2Bridge (coordinates answer Comparator)
open ProjectedCensusFV2TupleQueries (tuple)
open ProjectedCensusFV2HashSpec (applySeed)
open ProjectedCensusFV2SeedList (pairs code)

open ProjectedCensusFV2SortedGrow (ordered)
open ProjectedCensusFV2Exact (bit digit)

theorem injective {m : ℕ} : Function.Injective (@word m) := by
  intro a c h
  funext i
  have e := congrArg (fun w : Word => w[i.val]?) h
  have inj : ∀ x y : ZMod 2, bit x = bit y → x = y := by decide
  apply inj
  simpa [word,i.isLt] using e

theorem unequal {k : α → ℕ} {v w : (i : α) → Bits (k i)}
    (hv : FieldTime x v) (hw : FieldTime x w) :
    BitTime x (fun i => decide (v i ≠ w i)) := by
  have e := thenRun (pair hv hw) (ProjectedCensusFV2WordTest.eq _ _)
  have r (i : α) : (word (v i) = word (w i)) ↔ v i = w i := injective.eq_iff
  simpa only [r,decide_not] using
    logic (fun a _ => !a) _ _ e e

variable {β : α → Type} [∀ i, DecidableEq (β i)]

def keep {i : α} (rs : List (Reply Word (β i))) (w : Word) :=
  rs.all fun r => decide (r.1 w ≠ r.2)

theorem filtered_eq (i : α) (rs : List (Reply Word (β i))) (S : Finset Word) :
    ordered (prune rs S) = (ordered S).filter (keep (i := i) rs) := by
  have e : ((ordered S).filter (keep (i := i) rs)).toFinset = prune rs S := by
    ext w
    simp only [List.mem_toFinset,List.mem_filter,ordered,Finset.mem_sort,keep,
      List.all_eq_true,decide_eq_true_eq,mem_prune]
  have p : ((ordered S).filter (keep (i := i) rs)).SortedLT :=
    ((Finset.sortedLT_sort S).pairwise.filter _).sortedLT
  rw [← e,ordered]
  exact (List.toFinset_sort _ p.nodup).2 p.sortedLE.pairwise

theorem pruneTime (rs : (i : α) → List (Reply Word (β i))) (S : α → Finset Word)
    (hs : Poly x (fun i => serialize (ordered (S i))))
    (h : each x (fun i w => [keep (i := i) (rs i) w])) :
    Poly x (fun i => serialize (ordered (prune (rs i) (S i)))) := by
  simp only [fun i => filtered_eq i (rs i) (S i)]
  exact filtered _ (fun i => keep (i := i) (rs i)) hs h

end ProjectedCensusFV2PruneTime

#print axioms ProjectedCensusFV2PruneTime.injective
#print axioms ProjectedCensusFV2PruneTime.unequal
#print axioms ProjectedCensusFV2PruneTime.keep
#print axioms ProjectedCensusFV2PruneTime.filtered_eq
#print axioms ProjectedCensusFV2PruneTime.pruneTime
