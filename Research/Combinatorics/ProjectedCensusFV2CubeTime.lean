module
public import Research.Combinatorics.ProjectedCensusFV2FieldWire

@[expose] public section
namespace ProjectedCensusFV2CubeTime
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

open ProjectedCensusFV2Search (vectors vectors_length)
open ProjectedCensusFV2IterationData (iterate fields)
open ProjectedCensusFV2ListScan (codec)

def cube (n : ℕ) := (vectors n).map word

theorem next (n : ℕ) : cube (n+1) =
    (cube n).map (List.cons false) ++ (cube n).map (List.cons true) := by
  have head (t : ZMod 2) (u : Bits n) : word (Fin.cons t u) = bit t :: word u := by
    simp [word,List.ofFn_succ]
  simp [cube,vectors,List.map_map,Function.comp_def,head,bit]

theorem size (n : ℕ) : (serialize (cube n)).length = 2^n * (2*n+2) + 1 := by
  have h (l : List (Bits n)) : (data (l.map word)).length = l.length * (2*n+2) := by
    induction l with
    | nil => simp [data]
    | cons u l ih =>
      simp only [List.map_cons,data,List.flatMap_cons,List.length_append,emit,
        List.length_cons,entry_length,ProjectedCensusFV2FieldWire.length,Nat.succ_mul] at *
      omega
  simp [cube,ProjectedCensusFV2ListScan.codec,h,vectors_length]

theorem build (hb : NatTime x b) (hc : NatTime x (fun i => 2^b i)) :
    Poly x (fun i => serialize (cube (b i))) := by
  let s := fun (_ : α) j => serialize (cube j)
  have two : NatTime x (fun _ => 2) := constant _ _
  have t := plus _ _ (ProjectedCensusFV2UnaryMath.mul _ _ two hb) two
  have p := plus _ _ (ProjectedCensusFV2UnaryMath.mul _ _ hc t)
    (show NatTime x (fun _ => 1) from constant _ _)
  apply iterate b s _ hb (constant _ (serialize (cube 0))) p
  · intro i j hj
    simp only [s,size,encodeNat,List.length_append,List.length_replicate,List.length_cons,List.length_nil]
    have h := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hj)
      (show 2*j+2 ≤ 2*b i+2 by omega)
    omega
  · have u := (fields x b s).2
    let l := fun a : Index b => cube a.val.2
    have f (c : Bool) := mapWords l (fun _ => List.cons c) u
      (concat (constant _ [c]) (element _))
    simp only [s,next,ProjectedCensusFV2ListScan.codec,data,List.flatMap_append,List.append_assoc]
    simpa only [s,l,ProjectedCensusFV2ListScan.codec,data] using concat (strip _ (f false)) (f true)

end ProjectedCensusFV2CubeTime

#print axioms ProjectedCensusFV2CubeTime.cube
#print axioms ProjectedCensusFV2CubeTime.next
#print axioms ProjectedCensusFV2CubeTime.size
#print axioms ProjectedCensusFV2CubeTime.build
