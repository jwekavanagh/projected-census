module
public import Research.Combinatorics.ProjectedCensusFV2TranslateTime

@[expose] public section
namespace ProjectedCensusFV2OrderTime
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
open ProjectedCensusFV2RootTable (Table Models translate columns orderX child reduce)
open ProjectedCensusFV2EquationStep (agree)
variable {A : (i : α) → Table (F (D i))}
open ProjectedCensusFV2DenseTime (DT dense transport read construct)
open ProjectedCensusFV2RootSearch (test leaf)

def occupied {D : Dim} (k : ℕ) (A : Table (F D)) (j : ℕ) :=
  !((List.range (k+1)).all (fun i => decide (A i j = 0)))

theorem mem {D : Dim} (k b : ℕ) (A : Table (F D)) (j : ℕ) :
    j ∈ columns k b A ↔ j ∈ List.range (b+1) ∧ occupied k A j = true := by
  simp [columns,occupied,Finset.Nonempty]

theorem first_eq {D : Dim} (k b : ℕ) (A : Table (F D)) :
    orderX k b A = ((List.range (b+1)).find? (occupied k A)).getD 0 := by
  simp only [orderX]
  cases e : (List.range (b+1)).find? (occupied k A) with
  | none =>
    split
    next h =>
      obtain ⟨j,hj⟩ := h
      obtain ⟨m,t⟩ := (mem _ _ _ _).mp hj
      simp [List.find?_eq_none.mp e j m] at t
    rfl
  | some j =>
    have hj := (mem k b A j).mpr ⟨List.mem_of_find?_eq_some e,List.find?_some e⟩
    have h : (columns k b A).Nonempty := ⟨j,hj⟩
    simp only [h,↓reduceDIte,Option.getD_some]
    apply le_antisymm (Finset.min'_le _ _ hj)
    obtain ⟨m,t⟩ := (mem _ _ _ _).mp (Finset.min'_mem _ h)
    obtain ⟨_,l,r,eq,none⟩ := List.find?_eq_some_iff_append.mp e
    have sorted := List.pairwise_lt_range (n := b+1)
    rw [eq,List.pairwise_append,List.pairwise_cons] at sorted
    rw [eq,List.mem_append,List.mem_cons] at m
    rcases m with m | m | m
    · have := none _ m
      simp [t] at this
    · exact m.ge
    exact (sorted.2.1.1 _ m).le

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) : NatTime x (fun i => orderX (k i) (b i) (A i)) := by
  simp only [NatTime,first_eq]
  apply ProjectedCensusFV2EveryTime.choose (β := fun _ => ℕ) (fun i => List.range (b i+1))
    (fun _ => encodeNat) _ (fun _ => 0)
    (ProjectedCensusFV2TupleQueries.listRange _ _ (inc hb) (params_spec _ _).1) _ (constTime x 0)
  let I := Σ _ : α, ℕ
  let r := fun i : I => i.1
  let y := fun i : I => encodeNat i.2
  have u := first (x ∘ r) y
  have v := second (x ∘ r) y
  apply negate
  apply ProjectedCensusFV2EveryTime.range _ _ (thenRun u (reindex (inc hk) r))
  let z := fun i : Index (fun i : I => k i.1+1) => i.val.1
  have p := params_spec (fun i : I => entry (x i.1) ++ y i) (fun i => k i.1+1)
  have ctx := thenRun p.2 (reindex u z)
  have g := move h (r ∘ z) ctx
  exact same (read g (lift (thenRun u (reindex hk r))) (lift (thenRun u (reindex hb r)))
    (transport (r ∘ z) ctx ha) p.1 (lift v)) (zero g)

end ProjectedCensusFV2OrderTime

#print axioms ProjectedCensusFV2OrderTime.occupied
#print axioms ProjectedCensusFV2OrderTime.mem
#print axioms ProjectedCensusFV2OrderTime.first_eq
#print axioms ProjectedCensusFV2OrderTime.time
