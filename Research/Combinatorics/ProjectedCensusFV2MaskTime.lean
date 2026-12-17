module
public import Research.Combinatorics.ProjectedCensusFV2ArityTime

@[expose] public section
namespace ProjectedCensusFV2MaskTime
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
open ProjectedCensusFV2EncodedLoop (expand transform)
open ProjectedCensusFV2Exact (dimension)
open ProjectedCensusFV2Explicit (order parameters family)
open ProjectedCensusFV2Search (vectors vectors_length)
open ProjectedCensusFV2ModulusTime (Points outer inner)
open ProjectedCensusFV2Hash (seeds)
open ProjectedCensusFV2HashSpec (applySeed family_eq)
open ProjectedCensusFV2CubeTime (build)

open ProjectedCensusFV2Masks (mask)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2Exact (readBit)
open ProjectedCensusFV2Shift (mul unit)
open ProjectedCensusFV2FieldProduct (powers product)

def codes (l : List ℕ) := serialize (l.map encodeNat)

def part (f : ℕ → Bool) (j : ℕ) := if f j then emit (encodeNat j) else []

theorem desc (f : ℕ → Bool) (n : ℕ) :
    data ((mask f n).map encodeNat) =
      (List.range n).flatMap (fun i => part f (n-1-i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons,List.flatMap_map]
    simp only [Nat.add_sub_cancel,Nat.sub_zero]
    have e : (fun i => part f (n-(i+1))) = (fun i => part f (n-1-i)) := by
      funext i
      rw [show n-(i+1) = n-1-i by omega]
    rw [e,← ih]
    cases h : f n <;> simp [mask,h,part,data]

theorem make {n : α → ℕ} (f : α → ℕ → Bool) (hn : NatTime x n)
    (h : BitTime (params x n) (fun a => f a.val.1 (n a.val.1-1-a.val.2))) :
    Poly x (fun i => codes (mask (f i) (n i))) := by
  apply pack
  simp only [desc]
  apply generate n (fun i j => part (f i) (n i-1-j)) hn
  have u := diff (diff (lift (n := n) hn)
    (show NatTime (params x n) (fun _ => 1) from constant _ _)) (params_spec x n).1
  exact conditional h (concat (constant _ [true]) (thenRun u (escape _))) (constant _ [])

theorem readTime {j : α → ℕ} (hv : FieldTime x v) (hj : NatTime x j) :
    BitTime x (fun i => readBit (j i) (v i)) := by
  have e (i : α) : readBit (j i) (v i) = bit (ProjectedCensusFV2Search.get (v i) (j i)) := by
    unfold readBit ProjectedCensusFV2Search.get
    split <;> simp [bit]
  simp only [e]
  exact atIndex _ hv hj

def coeff {m : ℕ} (z a c : Bits m) (l t : ℕ) :=
  readBit l (mul z c ((mul z a)^[t] (unit m)))

theorem maskTime {n l : α → ℕ} (hz : FieldTime x z) (hv : FieldTime x v)
    (hw : FieldTime x w) (hl : NatTime x l) (hn : NatTime x n) :
    Poly x (fun i => codes (mask (coeff (z i) (v i) (w i) (l i)) (n i))) := by
  apply make _ hn
  have t := diff (diff (lift (n := n) hn)
    (show NatTime (params x n) (fun _ => 1) from constant _ _)) (params_spec x n).1
  have h := powers (b := fun a : Index n => b a.val.1) (z := fun a => z a.val.1)
    (v := fun a => v a.val.1) (lift hz) (lift hv) t
  exact readTime (product (b := fun a : Index n => b a.val.1) (z := fun a => z a.val.1)
    (v := fun a => w a.val.1) (lift hz) (lift hw) h) (lift hl)

end ProjectedCensusFV2MaskTime

#print axioms ProjectedCensusFV2MaskTime.codes
#print axioms ProjectedCensusFV2MaskTime.part
#print axioms ProjectedCensusFV2MaskTime.desc
#print axioms ProjectedCensusFV2MaskTime.make
#print axioms ProjectedCensusFV2MaskTime.readTime
#print axioms ProjectedCensusFV2MaskTime.coeff
#print axioms ProjectedCensusFV2MaskTime.maskTime
