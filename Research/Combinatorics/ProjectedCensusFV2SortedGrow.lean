module
public import Research.Combinatorics.ProjectedCensusFV2CompareTime

@[expose] public section
namespace ProjectedCensusFV2SortedGrow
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

def children (x : Word) := [x ++ [false],x ++ [true]]

theorem strict {x y : Word} (h : x < y) (e : x.length = y.length) (a b : Bool) :
    x ++ [a] < y ++ [b] := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons c x ih =>
    cases y with
    | nil => simp at e
    | cons d y =>
      rw [List.cons_append,List.cons_append,List.cons_lt_cons_iff]
      rcases List.cons_lt_cons_iff.mp h with u | ⟨u,v⟩
      · exact Or.inl u
      · exact Or.inr ⟨u,ih v (by simpa using e)⟩

def ordered (S : Finset Word) := S.sort (· ≤ ·)

theorem order (S : Finset Word) (n : ℕ) (h : ∀ w ∈ S, List.length w = n) :
    ordered (grow S) = (ordered S).flatMap children := by
  have eq : ((ordered S).flatMap children).toFinset = grow S := by
    ext w
    simp only [ordered,List.mem_toFinset,List.mem_flatMap,Finset.mem_sort,
      children,List.mem_cons,List.not_mem_nil,or_false,grow,Finset.mem_union,Finset.mem_image]
    grind
  have p : ((ordered S).flatMap children).SortedLT := by
    rw [List.sortedLT_iff_pairwise,List.pairwise_flatMap]
    constructor
    · intro a ha
      clear ha
      have e : a ++ [false] < a ++ [true] := by
        induction a with
        | nil => decide
        | cons b a ih => exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl,ih⟩)
      simp [children,e]
    · apply (Finset.sortedLT_sort S).pairwise.imp_of_mem
      intro a b ha hb lt x hx y hy
      have e := (h a (by simpa using ha)).trans (h b (by simpa using hb)).symm
      simp only [children,List.mem_cons,List.not_mem_nil,or_false] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> exact strict lt e _ _
  rw [← eq,ordered]
  exact (List.toFinset_sort _ p.nodup).2 p.sortedLE.pairwise

theorem growTime (S : α → Finset Word) (n : α → ℕ)
    (h : ∀ i w, w ∈ S i → List.length w = n i)
    (hs : Poly x (fun i => serialize (ordered (S i)))) :
    Poly x (fun i => serialize (ordered (grow (S i)))) := by
  simp only [fun i => order (S i) (n i) (h i)]
  apply pack
  have u (b : Bool) : each x (fun _ w => emit (w ++ [b])) :=
    concat (constant _ [true]) (thenRun (concat (element x) (constant _ [b])) (escape _))
  simpa only [data,List.flatMap_assoc,children,List.flatMap_cons,List.flatMap_nil,
    List.append_nil] using loop _ (fun _ w => emit (w ++ [false]) ++ emit (w ++ [true])) hs (concat (u false) (u true))

end ProjectedCensusFV2SortedGrow

#print axioms ProjectedCensusFV2SortedGrow.children
#print axioms ProjectedCensusFV2SortedGrow.strict
#print axioms ProjectedCensusFV2SortedGrow.ordered
#print axioms ProjectedCensusFV2SortedGrow.order
#print axioms ProjectedCensusFV2SortedGrow.growTime
