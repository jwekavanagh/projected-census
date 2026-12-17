module
public import Research.Combinatorics.ProjectedCensusFV2JointWitness

@[expose] public section
namespace ProjectedCensusFV2JointTime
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

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2ForcedBits
variable {s : (i : α) → Batch (t i)}

theorem offset (hm : NatTime x m) (hj : NatTime x j) :
    NatTime x (fun i => j i*(m i+1)) :=
  mul _ _ hj (plus _ (fun _ => 1) hm (constant _ _))

theorem sideTime (hm : NatTime x m) (hj : NatTime x j) (hu : Poly x u) :
    BitTime x (fun i => side (m i) (u i) (j i)) := read hu (offset hm hj)

theorem labelsTime (ht : NatTime x t) (hm : NatTime x m) (hu : Poly x u) :
    FieldTime (b := t) x (fun i => labels (t i) (m i) (u i)) := by
  simp only [FieldTime,word,labels,show ∀ a : Bool, bit (digit a) = a by decide]
  apply tab _ _ ht
  exact sideTime (lift hm) (params_spec x t).1 (lift hu)

theorem chunkTime {n : α → ℕ} (hm : NatTime x m) (hj : NatTime x j)
    (hn : NatTime x n) (hu : Poly x u) :
    Poly x (fun i => chunk (m i) (u i) (j i) (n i)) := by
  apply tab _ _ hn
  have a := plus _ (fun _ => 1) (offset hm hj) (constant _ _)
  exact read (lift hu) (plus _ _ (lift a) (params_spec x n).1)

theorem individual {c : α → Side} (hm : NatTime x m) (hj : NatTime x j)
    (hu : Poly x u) (hc : Poly x (fun i => packet (m i) (j i) (c i))) :
    BitTime x (fun i => accepts (m i) (u i) (j i) (c i)) := by
  let a := fun i => encode (c i false) 0
  let b := fun i => encode (c i true) 0
  let r := fun i => encodeNat (j i) ++ List.replicate (m i -
    ((entry (a i)).length+(entry (b i)).length+j i+1)) false
  let y := fun i => entry (b i) ++ r i
  have ha := thenRun hc (first a y)
  have hb := thenRun (thenRun hc (second a y)) (first b r)
  let v := fun i => c i (side (m i) (u i) (j i))
  have e (i : α) : encode (v i) 0 = if side (m i) (u i) (j i) then b i else a i := by
    unfold v
    cases side (m i) (u i) (j i) <;> rfl
  have hv : Poly x (fun i => encode (v i) 0) := by
    simp only [e]
    exact conditional (sideTime hm hj hu) hb ha
  have hn := (ProjectedCensusFV2CircuitHeader.header v (fun _ => 0) hv).1
  exact thenRun (pair hv (chunkTime hm hj hn hu)) (ProjectedCensusFV2PreCheck.check v _ _)

theorem all (hm : NatTime x m) (ht : NatTime x t) (hu : Poly x u)
    (hs : Poly x (fun i => stream (m i) (s i))) :
    BitTime x (fun i => joint (m i) (s i) (u i)) := by
  apply ProjectedCensusFV2EveryTime.check
  apply tab _ _ ht
  let l := fun i => List.ofFn fun j => packet (m i) j.val (s i j)
  have lt (a : Index t) : a.val.2 < (l a.val.1).length := by simpa [l] using a.property
  have g := thenRun (concat (params_spec x t).1 (lift hs))
    (ProjectedCensusFV2ListAccess.get (fun a : Index t => l a.val.1) (fun a => a.val.2) lt)
  simp only [l,List.getElem_ofFn] at g
  exact individual (c := fun a : Index t => s a.val.1 ⟨a.val.2,a.property⟩)
    (lift hm) (params_spec x t).1 (lift hu) g

end ProjectedCensusFV2JointTime

#print axioms ProjectedCensusFV2JointTime.offset
#print axioms ProjectedCensusFV2JointTime.sideTime
#print axioms ProjectedCensusFV2JointTime.labelsTime
#print axioms ProjectedCensusFV2JointTime.chunkTime
#print axioms ProjectedCensusFV2JointTime.individual
#print axioms ProjectedCensusFV2JointTime.all
