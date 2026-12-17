module
public import Research.Combinatorics.ProjectedCensusFV2BitTab

@[expose] public section
namespace ProjectedCensusFV2FieldWire
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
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

def word {n : ℕ} (v : Bits n) : Word := List.ofFn (fun j => bit (v j))

abbrev FieldTime (x : α → Word) {b : α → ℕ} (v : (i : α) → Bits (b i)) :=
  Poly x (fun i => word (v i))

theorem length {n : ℕ} (v : Bits n) : (word v).length = n := List.length_ofFn

theorem width (h : FieldTime x v) : NatTime x b := by
  simpa only [length] using thenRun h (ProjectedCensusFV2UnaryMath.length _)

theorem get {n : ℕ} (v : Bits n) (j : ℕ) :
    (word v)[j]?.getD false = bit (ProjectedCensusFV2Search.get v j) := by
  by_cases e : j < n
  · simp [word,ProjectedCensusFV2Search.get,e]
  · simp [word,ProjectedCensusFV2Search.get,e,bit]

theorem coord {j : (i : α) → Fin (b i)} (h : FieldTime x v)
    (hj : NatTime x (fun i => (j i).val)) : BitTime x (fun i => bit (v i (j i))) := by
  have e (i : α) : (word (v i))[(j i).val]?.getD false = bit (v i (j i)) := by
    rw [get,ProjectedCensusFV2Search.get,dite_eq_left (j i).isLt]
  simpa only [e] using read h hj

theorem atIndex (n : α → ℕ) (h : FieldTime x v) (hn : NatTime x n) :
    BitTime x (fun i => bit (ProjectedCensusFV2Search.get (v i) (n i))) := by
  simpa only [get] using read h hn

theorem coordinate (h : FieldTime x v) :
    BitTime (params x b) (fun a => bit (v a.val.1 ⟨a.val.2,a.property⟩)) :=
  coord (v := fun a : Index b => v a.val.1) (j := fun a => ⟨a.val.2,a.property⟩)
    (lift h) (params_spec x b).1

theorem add (h : FieldTime x v) (g : FieldTime x w) :
    FieldTime x (fun i => v i + w i) := by
  apply tab _ _ (width h)
  simp only [Pi.add_apply,bit_sum]
  exact logic (fun a b => a != b) _ _ (coordinate h) (coordinate g)

theorem zero (hb : NatTime x b) : FieldTime x (fun i => (0 : Bits (b i))) := by
  apply tab _ _ hb
  exact constant _ [bit 0]

end ProjectedCensusFV2FieldWire

#print axioms ProjectedCensusFV2FieldWire.word
#print axioms ProjectedCensusFV2FieldWire.length
#print axioms ProjectedCensusFV2FieldWire.width
#print axioms ProjectedCensusFV2FieldWire.get
#print axioms ProjectedCensusFV2FieldWire.coord
#print axioms ProjectedCensusFV2FieldWire.atIndex
#print axioms ProjectedCensusFV2FieldWire.coordinate
#print axioms ProjectedCensusFV2FieldWire.add
#print axioms ProjectedCensusFV2FieldWire.zero
