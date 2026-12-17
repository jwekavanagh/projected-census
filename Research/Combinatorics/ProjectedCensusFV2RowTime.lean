module
public import Research.Combinatorics.ProjectedCensusFV2GridTime

@[expose] public section
namespace ProjectedCensusFV2RowTime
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

abbrev Coeff (D : Dim) (k b : ℕ) := Grid k b (F D)
abbrev Basis (D : Dim) (k b : ℕ) := Grid k b (Coeff D k b)

def vector {D : Dim} {k b : ℕ} (u : Coeff D k b) := matrix (fun j => code (u j))
def table {D : Dim} {k b : ℕ} (B : Basis D k b) := matrix (fun j => vector (B j))

abbrev VT (x : α → Word) {D : α → Dim} {k b : α → ℕ} (u : (i : α) → Coeff (D i) (k i) (b i)) :=
  Poly x (fun i => vector (u i))
abbrev BT (x : α → Word) {D : α → Dim} {k b : α → ℕ} (B : (i : α) → Basis (D i) (k i) (b i)) :=
  Poly x (fun i => table (B i))

variable {u : (i : α) → Coeff (D i) (k i) (b i)} {B : (i : α) → Basis (D i) (k i) (b i)}

theorem entryTime (h : VT x u) (hp : LTm x p) : FT x (fun i => u i (p i)) :=
  access (fun i j => code (u i j)) h hp

theorem vectorTime (h : BT x B) (hp : LTm x p) : VT x (fun i => B i (p i)) :=
  access (fun i j => vector (B i j)) h hp

def functional {D : Dim} {k : ℕ} (b : ℕ) (a c : F D) (u : Coeff D k b) :=
  row b (a,fun j => c^j.val) u

theorem time (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b) (ha : FT x a) (hc : FT x c)
    (hu : VT x u) : FT x (fun i => functional (b i) (a i) (c i) (u i)) := by
  let r := fun i : Index k => i.val.1
  let z := fun i : Index (b ∘ r) => i.val.1
  let j := fun i : Index k => (⟨i.val.2,i.property⟩ : Fin (k (r i)))
  let l := fun i : Index (b ∘ r) => (⟨i.val.2,i.property⟩ : Fin (b (r (z i))))
  have p := params_spec x k
  have q := params_spec (params x k) (b ∘ r)
  have h1 := move h r p.2
  have h2 := move h1 z q.2
  have f : FT (D := D ∘ r) (params x k) (fun i => c (r i) ^ (j i).val) :=
    pow h1 (a := fun i => c (r i)) (lift hc) p.1
  have g := pow h2 (a := fun i => a (r (z i))) (lift (lift ha)) q.1
  have v := entryTime (u := fun i => u (r (z i))) (p := fun i => (j (z i),l i))
    (lift (n := b ∘ r) (lift hu)) (concat (lift p.1) q.1)
  unfold functional row
  apply sum h hk
  apply times h1 _ f
  exact sum h1 (n := b ∘ r) (lift hb) _ (times h2 v g)

end ProjectedCensusFV2RowTime

#print axioms ProjectedCensusFV2RowTime.vector
#print axioms ProjectedCensusFV2RowTime.table
#print axioms ProjectedCensusFV2RowTime.entryTime
#print axioms ProjectedCensusFV2RowTime.vectorTime
#print axioms ProjectedCensusFV2RowTime.functional
#print axioms ProjectedCensusFV2RowTime.time
