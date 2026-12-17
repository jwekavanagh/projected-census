module
public import Research.Combinatorics.ProjectedCensusFV2EncodedLoop

@[expose] public section
namespace ProjectedCensusFV2SeedList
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

theorem order_eq (n : ℕ) : List.ofFn (order n) = vectors n := by
  apply List.ext_getElem
  · simp [vectors_length]
  · intro j hj hk
    rw [List.getElem_ofFn]
    rfl

def pairs (n : ℕ) := (vectors n).flatMap fun a => (vectors n).map fun c => (a,c)

def code {n : ℕ} (p : Bits n × Bits n) : Word := entry (word p.1) ++ word p.2

theorem list_eq (d k : ℕ) : family d k =
    (pairs (dimension d k)).map (fun p => applySeed d k p.1 p.2) := by
  rw [family_eq]
  have e : seeds (parameters d k).index = pairs (dimension d k) := by
    change seeds (order (dimension d k)) = _
    unfold seeds pairs
    rw [order_eq]
  rw [e]
  rfl

theorem table (hb : NatTime x b) (hp : NatTime x (fun i => 2^b i)) :
    Poly x (fun i => serialize ((pairs (b i)).map code)) := by
  have h := build hb hp
  simp only [pairs,List.map_flatMap,List.map_map,Function.comp_def]
  apply expand (fun i => vectors (b i)) (fun _ => word) _ h
  apply transform (fun a : Points b => vectors (b a.1)) (fun _ => word) _ (outer b h)
  exact pair (outer (fun a : Points b => b a.1) (inner x b)) (inner _ _)

variable {d k : α → ℕ}

theorem values (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (u : (i : α) → Fin (d i) → Bool) (hu : Poly x (fun i => List.ofFn (u i))) :
    Poly x (fun i => serialize ((family (d i) (k i)).map (fun f => word (f (u i))))) := by
  let m := fun i => dimension (d i) (k i)
  let P := Σ i, Bits (m i) × Bits (m i)
  let a := fun r : P => word r.2.1
  let c := fun r : P => word r.2.2
  let y := fun r : P => x r.1
  let q := fun r : P => code r.2
  have liftP {t : α → Word} (h : Poly x t) :
      Poly (fun r : P => entry (y r) ++ q r) (fun r => t r.1) :=
    thenRun (first y q) (reindex h Sigma.fst)
  obtain ⟨hm,hn⟩ := ProjectedCensusFV2SeedTime.dims hd hk hp
  simp only [list_eq,List.map_map,Function.comp_def]
  apply transform (fun i => pairs (m i)) (fun _ => code) _ (table hm hn)
  exact ProjectedCensusFV2SeedTime.run (d := fun r : P => d r.1) (k := fun r => k r.1)
    (liftP hd) (liftP hk) (liftP hp) (fun r => r.2.1) (fun r => r.2.2) (fun r => u r.1)
    (thenRun (second y q) (first a c)) (thenRun (second y q) (second a c)) (liftP hu)

end ProjectedCensusFV2SeedList

#print axioms ProjectedCensusFV2SeedList.order_eq
#print axioms ProjectedCensusFV2SeedList.pairs
#print axioms ProjectedCensusFV2SeedList.code
#print axioms ProjectedCensusFV2SeedList.list_eq
#print axioms ProjectedCensusFV2SeedList.table
#print axioms ProjectedCensusFV2SeedList.values
