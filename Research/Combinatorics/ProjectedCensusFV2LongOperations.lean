module
public import Research.Combinatorics.ProjectedCensusFV2LongField

@[expose] public section
namespace ProjectedCensusFV2LongOperations
open ProjectedCensusFV2Triple hiding index
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer hiding Table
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

theorem choose {p : α → Bool} (hp : BitTime x p) (ha : FT x a) (hc : FT x c) :
    FT x (fun i => if p i then a i else c i) := by
  simp only [FT,apply_ite ProjectedCensusFV2LongField.code]
  exact conditional hp ha hc

theorem same (ha : FT x a) (hc : FT x c) : BitTime x (fun i => decide (a i = c i)) := by
  have e (i : α) : code (a i) = code (c i) ↔ a i = c i :=
    ProjectedCensusFV2PruneTime.injective.eq_iff
  simpa only [e] using thenRun (pair ha hc) (ProjectedCensusFV2WordTest.eq _ _)

def elements (D : Dim) : List (F D) := ProjectedCensusFV2Search.vectors D.val

theorem inverse_eq {D : Dim} (a : F D) :
    a⁻¹ = ((elements D).find? (fun j => decide (a*j = 1))).getD 0 := by
  cases e : (elements D).find? (fun j => decide (a*j = 1)) with
  | some j =>
    have eq := List.find?_some e
    exact inv_eq_of_mul_eq_one_right (of_decide_eq_true eq)
  | none =>
    by_cases h : a = 0
    · simp [h]
    have mem : a⁻¹ ∈ elements D := by
      unfold elements
      rw [← ProjectedCensusFV2SeedList.order_eq]
      exact List.mem_ofFn.mpr ((ProjectedCensusFV2Explicit.order D.val).surjective _)
    have ne := List.find?_eq_none.mp e _ mem
    simp [h] at ne

theorem divide (h : Ready x D) (ha : FT x a) (hc : FT x c) :
    FT x (fun i => a i / c i) := by
  simp only [div_eq_mul_inv,inverse_eq]
  apply times h ha
  apply ProjectedCensusFV2EveryTime.choose (β := fun i => F (D i)) (fun i => elements (D i))
    (fun _ => code) _ (fun _ => 0) (ProjectedCensusFV2CubeTime.build h.1 h.2) _ (zero h)
  let I := Σ i, F (D i)
  let r := fun i : I => i.1
  let v := fun i : I => code i.2
  have u := first (x ∘ r) v
  have g := move h r u
  exact same (times (a := fun i => c (r i)) (c := fun i : I => i.2) g
    (thenRun u (reindex hc r)) (second (x ∘ r) v)) (one g)

theorem sum (h : Ready x D) (hn : NatTime x n)
    (u : (i : α) → Fin (n i) → F (D i))
    (hu : FT (D := fun a : Index n => D a.val.1) (params x n)
      (fun a => u a.val.1 ⟨a.val.2,a.property⟩)) : FT x (fun i => ∑ j, u i j) := by
  have e (i : α) : raw (∑ j, u i j) = ∑ j, raw (u i j) := by
    let g : F (D i) →+ Bits (D i).val := ⟨⟨raw,rfl⟩,fun _ _ => rfl⟩
    exact map_sum g (u i) Finset.univ
  simp only [FT,ProjectedCensusFV2LongField.code,e]
  exact ProjectedCensusFV2FieldSum.sum (fun i j => raw (u i j)) h.1 hn hu

end ProjectedCensusFV2LongOperations

#print axioms ProjectedCensusFV2LongOperations.choose
#print axioms ProjectedCensusFV2LongOperations.same
#print axioms ProjectedCensusFV2LongOperations.elements
#print axioms ProjectedCensusFV2LongOperations.inverse_eq
#print axioms ProjectedCensusFV2LongOperations.divide
#print axioms ProjectedCensusFV2LongOperations.sum
