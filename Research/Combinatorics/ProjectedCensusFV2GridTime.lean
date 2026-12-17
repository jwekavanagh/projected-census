module
public import Research.Combinatorics.ProjectedCensusFV2WordArray

@[expose] public section
namespace ProjectedCensusFV2GridTime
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

abbrev Cell (k b : ℕ) := Fin k × Fin b
abbrev Grid (k b : ℕ) (Y : Type) := Cell k b → Y

def matrix {k b : ℕ} (g : Grid k b Word) :=
  array (fun i => array (fun j => g (i,j)))

def loc {k b : ℕ} (p : Cell k b) := encodeNat p.1.val ++ encodeNat p.2.val

abbrev LTm (x : α → Word) {k b : α → ℕ} (p : (i : α) → Cell (k i) (b i)) :=
  Poly x (fun i => loc (p i))

variable {p r : (i : α) → Cell (k i) (b i)}

theorem coords (h : LTm x p) :
    IT x (fun i => (p i).1) ∧ IT x (fun i => (p i).2) :=
  pieces (fun i => (p i).1.val) (fun i => encodeNat (p i).2.val) h

theorem eq (hp : LTm x p) (hr : LTm x r) : BitTime x (fun i => decide (p i = r i)) := by
  have h := logic (· && ·) _ _
    (ProjectedCensusFV2MatrixOps.same (coords hp).1 (coords hr).1)
    (ProjectedCensusFV2MatrixOps.same (coords hp).2 (coords hr).2)
  simpa [Prod.ext_iff] using h

variable {g : (i : α) → Grid (k i) (b i) Word}

theorem make (hk : NatTime x k) (hb : NatTime x b)
    (h : ∀ {β : Type} (r : β → α) {y : β → Word} (j : (i : β) → Cell (k (r i)) (b (r i))),
      Poly y (fun i => x (r i)) → LTm y j → Poly y (fun i => g (r i) (j i))) :
    Poly x (fun i => matrix (g i)) := by
  unfold matrix
  apply build hk
  intro β r y i hy hi
  apply build (n := fun i => b (r i)) (thenRun hy (reindex hb r))
  intro γ z w j hw hj
  exact h (r ∘ z) (fun a => (i (z a),j a)) (thenRun hw (reindex hy z)) (concat (thenRun hw (reindex hi z)) hj)

theorem access (g : (i : α) → Grid (k i) (b i) Word)
    (h : Poly x (fun i => matrix (g i))) (hp : LTm x p) :
    Poly x (fun i => g i (p i)) := by
  have t := ProjectedCensusFV2WordArray.get (fun i j => array (fun l => g i (j,l)))
    h _ (coords hp).1
  exact ProjectedCensusFV2WordArray.get (fun i l => g i ((p i).1,l)) t _ (coords hp).2

theorem size {k b n : ℕ} (g : Grid k b Word) (h : ∀ j, (g j).length ≤ n) :
    (matrix g).length ≤ space k (space b n) :=
  arraySize _ (fun _ => arraySize _ (fun _ => h _))

end ProjectedCensusFV2GridTime

#print axioms ProjectedCensusFV2GridTime.matrix
#print axioms ProjectedCensusFV2GridTime.loc
#print axioms ProjectedCensusFV2GridTime.coords
#print axioms ProjectedCensusFV2GridTime.eq
#print axioms ProjectedCensusFV2GridTime.make
#print axioms ProjectedCensusFV2GridTime.access
#print axioms ProjectedCensusFV2GridTime.size
