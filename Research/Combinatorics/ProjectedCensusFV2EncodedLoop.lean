module
public import Research.Combinatorics.ProjectedCensusFV2SeedTime

@[expose] public section
namespace ProjectedCensusFV2EncodedLoop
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire



open ProjectedCensusFV2EveryTime (inputs)
variable {β : α → Type}

theorem expand (l : (i : α) → List (β i)) (enc : (i : α) → β i → Word)
    (f : (i : α) → β i → List Word) (hl : Poly x (fun i => serialize ((l i).map (enc i))))
    (h : Poly (inputs x enc) (fun a => serialize (f a.1 a.2))) :
    Poly x (fun i => serialize ((l i).flatMap (f i))) := by
  obtain ⟨g,t,e⟩ := ProjectedCensusFV2Totalize.extend (strip _ h)
  let k := fun i w => g (entry (x i) ++ w)
  have hk : each x k := applyTime (both x) t
  have eq (i : α) (u : β i) : k i (enc i u) = data (f i u) := e ⟨i,u⟩
  apply pack
  simpa only [List.flatMap_map,Function.comp_def,eq,data,List.flatMap_assoc] using
    loop _ k hl hk

theorem transform (l : (i : α) → List (β i)) (enc : (i : α) → β i → Word)
    (f : (i : α) → β i → Word) (hl : Poly x (fun i => serialize ((l i).map (enc i))))
    (h : Poly (inputs x enc) (fun a => f a.1 a.2)) :
    Poly x (fun i => serialize ((l i).map (f i))) := by
  obtain ⟨g,t,e⟩ := ProjectedCensusFV2Totalize.extend h
  let k := fun i w => g (entry (x i) ++ w)
  have hk : each x k := applyTime (both x) t
  have eq (i : α) (u : β i) : k i (enc i u) = f i u := e ⟨i,u⟩
  simpa only [List.map_map,Function.comp_def,eq] using mapWords _ k hl hk

theorem access (l : (i : α) → List (β i)) (enc : (i : α) → β i → Word)
    (n : α → ℕ) (lt : ∀ i, n i < (l i).length)
    (hl : Poly x (fun i => serialize ((l i).map (enc i)))) (hn : NatTime x n) :
    Poly x (fun i => enc i ((l i)[n i]'(lt i))) := by
  have h (i : α) : n i < ((l i).map (enc i)).length := by simpa using lt i
  simpa only [List.getElem_map] using thenRun (concat hn hl)
    (ProjectedCensusFV2ListAccess.get _ n h)

end ProjectedCensusFV2EncodedLoop

#print axioms ProjectedCensusFV2EncodedLoop.expand
#print axioms ProjectedCensusFV2EncodedLoop.transform
#print axioms ProjectedCensusFV2EncodedLoop.access
