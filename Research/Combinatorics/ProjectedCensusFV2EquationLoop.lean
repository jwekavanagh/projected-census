module
public import Research.Combinatorics.ProjectedCensusFV2EquationStep

@[expose] public section
namespace ProjectedCensusFV2EquationLoop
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
open ProjectedCensusFV2RangeLoop (Index params generate)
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
open ProjectedCensusFV2Kernel (basis solve eliminate solution)
open ProjectedCensusFV2Interpolation (row powers interpolate)
variable {p r : (i : α) → Cell (k i) (b i)}
open ProjectedCensusFV2RowTime (Coeff Basis VT BT vector table entryTime vectorTime functional)
variable {u : (i : α) → Coeff (D i) (k i) (b i)} {B : (i : α) → Basis (D i) (k i) (b i)}
open ProjectedCensusFV2AffineFilter (filterTime)
variable {J : (i : α) → List (Cell (k i) (b i))}
open ProjectedCensusFV2PivotList (AT order active)
open ProjectedCensusFV2EquationPivot (pivot start)
open ProjectedCensusFV2EquationStep (Data Good wire preserves agree unpack)
variable {S : (i : α) → Data (D i) (k i) (b i)}
variable {P : (i : α) → List (F (D i) × F (D i))}

def seed (D : Dim) (k b : ℕ) : Data D k b := (order k b,basis)

def output {D : Dim} {k b : ℕ} (s : Data D k b) : Coeff D k b :=
  match s.1 with
  | [] => fun _ => 0
  | j::_ => s.2 j

def state {D : Dim} (k b : ℕ) (P : List (F D × F D)) (n : ℕ) :=
  (P.take n).foldl ProjectedCensusFV2EquationStep.next (seed D k b)

theorem good {D : Dim} (k b : ℕ) (P : List (F D × F D)) (n : ℕ) :
    Good (state k b P n) := by
  unfold state
  generalize P.take n = l
  induction l using List.reverseRecOn with
  | nil =>
    exact ⟨List.nodup_ofFn.mpr finProdFinEquiv.symm.injective,(List.length_ofFn).le⟩
  | append_singleton l p ih =>
    rw [List.foldl_append]
    exact preserves _ _ ih

theorem step {D : Dim} (k b : ℕ) (P : List (F D × F D)) (n : ℕ) (lt : n < P.length) :
    state k b P (n+1) = ProjectedCensusFV2EquationStep.next (state k b P n) P[n] := by
  unfold state
  rw [List.take_succ_eq_append_getElem lt,List.foldl_append]
  rfl

theorem solve_eq {D : Dim} {k b : ℕ} (s : Data D k b) (P : List (F D × F D)) :
    output (P.foldl ProjectedCensusFV2EquationStep.next s) =
      solve (P.map (fun p => @functional D k b p.1 p.2)) s.1 s.2 := by
  induction P generalizing s with
  | nil => cases s with | mk J B => cases J <;> rfl
  | cons p P ih =>
    rw [List.foldl_cons,ih,List.map_cons,solve]
    simp only [ProjectedCensusFV2EquationStep.next,pivot]
    split <;> rename_i e <;> simp only [e]

theorem solution_eq {D : Dim} (k b : ℕ) (P : List (F D × F D)) :
    solution finProdFinEquiv.symm (P.map (fun p => @functional D k b p.1 p.2)) =
      output (state k b P P.length) := by
  rw [state,List.take_length,solve_eq,solution,ProjectedCensusFV2Kernel.run_eq]
  rfl

def budget (t k b : ℕ) :=
  2*space (k*b) (k+b+2)+1+space k (space b (space k (space b t)))

theorem bound {D : Dim} {k b : ℕ} (s : Data D k b) (h : Good s) :
    (wire s).length ≤ budget D.val k b := by
  have a : (active s.1).length ≤ space (k*b) (k+b+2) := by
    apply le_trans (ProjectedCensusFV2WordArray.size _ (k+b+2) ?_)
    · rw [List.length_map]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h.2) _
    intro w hw
    obtain ⟨⟨i,j⟩,_,rfl⟩ := List.mem_map.mp hw
    simp [loc,encodeNat]
    omega
  rw [wire,List.length_append,entry_length]
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ a) _)
    (ProjectedCensusFV2GridTime.size _ (fun _ =>
      ProjectedCensusFV2GridTime.size _ (fun _ => (ProjectedCensusFV2LongField.length _).le)))

end ProjectedCensusFV2EquationLoop

#print axioms ProjectedCensusFV2EquationLoop.seed
#print axioms ProjectedCensusFV2EquationLoop.output
#print axioms ProjectedCensusFV2EquationLoop.state
#print axioms ProjectedCensusFV2EquationLoop.good
#print axioms ProjectedCensusFV2EquationLoop.step
#print axioms ProjectedCensusFV2EquationLoop.solve_eq
#print axioms ProjectedCensusFV2EquationLoop.solution_eq
#print axioms ProjectedCensusFV2EquationLoop.budget
#print axioms ProjectedCensusFV2EquationLoop.bound
