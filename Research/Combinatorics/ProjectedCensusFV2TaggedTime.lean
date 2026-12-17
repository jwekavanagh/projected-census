module
public import Research.Combinatorics.ProjectedCensusFV2LayerMachine

@[expose] public section
namespace ProjectedCensusFV2TaggedTime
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
open ProjectedCensusFV2Search (select)
open ProjectedCensusFV2Projection (truncate coordinateProjection)
open ProjectedCensusFV2Hash (hashMap seeds embedBits replies)
open ProjectedCensusFV2HashValue (eval)
open ProjectedCensusFV2Shift (mul unit)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2Exact (readBit)
open ProjectedCensusFV2SortedGrow (ordered)
variable {q r B : ℕ} {M : Table q r} {d k j : α → ℕ}
open ProjectedCensusFV2PrefixHash (partialHash bitsAt response)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2PruneTime (keep unequal)
open ProjectedCensusFV2EncodedLoop (transform)
open ProjectedCensusFV2ReplyTable (Record Seed encodeRecord records answers passes)
open ProjectedCensusFV2PruneTime (pruneTime)
open ProjectedCensusFV2SortedGrow (growTime)
open ProjectedCensusFV2Projection (coordinate_card coordinateProjection_surjective)
open ProjectedCensusFV2Masks (Excludes envelope feasible)
open ProjectedCensusFV2Hash (spread faithful all_seeds seed_count)
open ProjectedCensusFV2Exact (candidates candidates_spec)
open ProjectedCensusFV2Bridge (Inputs common)
open ProjectedCensusFV2Masks (pad padded ExactAt)
open ProjectedCensusFV2Envelope (bits)
open ProjectedCensusFV2UnaryMath (mul power)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2LayerSpec (layers resultList)
open ProjectedCensusFV2LayerLoop (batch)
variable {H : α → ℕ}

theorem one {y : α → Word} (h : NatTime x H) (t : NatTime x j) (u : Poly x y) :
    Poly x (fun i => pad (H i) (j i) (y i)) := by
  have v := thenRun u (ProjectedCensusFV2UnaryMath.length _)
  have two : NatTime x (fun _ => 2) := constant _ _
  have r := diff h (plus _ _ (plus _ _ t (mul _ _ two v)) two)
  have z := ProjectedCensusFV2UnaryMath.replicate _ _ r (constant _ [false])
  have e (n : ℕ) : (List.replicate n [false]).flatten = List.replicate n false := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ,List.flatten_cons,ih]; rfl
  simp only [e] at z
  exact concat (concat (concat t v) u) z

theorem list (l : α → Inputs) (h : NatTime x H) (hl : Poly x (fun i => serialize (l i))) :
    Poly x (fun i => serialize (padded (H i) (l i))) := by
  let n := fun i => (l i).length
  let f := fun i j => pad (H i) j ((l i)[j]?.getD [])
  have eq (i : α) : padded (H i) (l i) = (List.range (n i)).map (f i) := by
    apply List.ext_getElem
    · simp [padded,n]
    · intro j hj _
      have lt : j < (l i).length := by simpa [padded] using hj
      simp [padded,f,lt]
  simp only [eq]
  apply ProjectedCensusFV2TupleQueries.listRange n f (ProjectedCensusFV2ListScan.length _ hl)
  have t := (params_spec x n).1
  refine one (H := fun a : Index n => H a.val.1) (y := fun a => (l a.val.1)[a.val.2]?.getD []) (lift h) t ?_
  have lt (a : Index n) : a.val.2 < (l a.val.1).length := a.property
  simp only [fun a : Index n => List.getElem?_eq_getElem (lt a),Option.getD_some]
  exact thenRun (concat t (lift hl)) (ProjectedCensusFV2ListAccess.get _ _ lt)

def tagged (C : Comparator) (H : ℕ) : Comparator :=
  fun xs i => C (padded H xs) ⟨i.val,by simp [padded]⟩

theorem same (C : Comparator) (H : ℕ) (xs : Inputs) :
    answer (tagged C H) xs = answer C (padded H xs) := by
  funext i
  unfold answer
  have e : (padded H xs).length = xs.length := by simp [padded]
  by_cases hi : i < xs.length
  · rw [dite_eq_left hi,dite_eq_left (hi.trans_eq e.symm)]
    rfl
  · rw [dite_eq_right hi,dite_eq_right (by rwa [e])]

theorem call (h : Costed M B) (l : α → Inputs) (t : NatTime x H)
    (len : ∀ i, (l i).length = k i) (hl : Poly x (fun i => serialize (l i))) :
    FieldTime (b := k) x (fun i => coordinates (k i)
      (answer (tagged (comparator M B) (H i))) (l i)) := by
  have e (i : α) : coordinates (k i) (answer (tagged (comparator M B) (H i))) (l i) =
      coordinates (k i) (answer (comparator M B)) (padded (H i) (l i)) := by
    funext j
    unfold coordinates
    rw [same]
  simp only [e]
  exact ProjectedCensusFV2CompareTime.response h (fun i => padded (H i) (l i)) k
    (fun i => by simp [padded,len]) (list l t hl)

end ProjectedCensusFV2TaggedTime

#print axioms ProjectedCensusFV2TaggedTime.one
#print axioms ProjectedCensusFV2TaggedTime.list
#print axioms ProjectedCensusFV2TaggedTime.tagged
#print axioms ProjectedCensusFV2TaggedTime.same
#print axioms ProjectedCensusFV2TaggedTime.call
