module
public import Research.Combinatorics.ProjectedCensusFV2MatrixTime

@[expose] public section
namespace ProjectedCensusFV2PivotScan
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
open Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2EveryTime (inputs)
variable {n : α → ℕ} {M N : (i : α) → Mat (n i) (n i)}
variable {a b c : (i : α) → Fin (n i)}
open ProjectedCensusFV2MatrixTime (MT IT wire assemble getRow cell unitTime enumeration)

abbrev Pos (n : α → ℕ) := Σ i, Fin (n i)
def env (x : α → Word) (n : α → ℕ) := inputs x (β := fun i => Fin (n i))
  (fun _ j => encodeNat j.val)

theorem up (n : α → ℕ) {y : α → Word} (h : Poly x y) :
    Poly (env x n) (fun p => y p.1) :=
  thenRun (first (fun p : Pos n => x p.1) (fun p => encodeNat p.2.val)) (reindex h Sigma.fst)

theorem pos (x : α → Word) (n : α → ℕ) :
    IT (env x n) (n := fun p : Pos n => n p.1) (fun p => p.2) :=
  second (fun p : Pos n => x p.1) (fun p => encodeNat p.2.val)

theorem find (hn : NatTime x n) (hc : IT x c) (f : (i : α) → Fin (n i) → Bool)
    (h : BitTime (env x n) (fun p => f p.1 p.2)) :
    IT x (fun i => ((List.finRange (n i)).find? (f i)).getD (c i)) := by
  apply ProjectedCensusFV2EveryTime.choose (β := fun i => Fin (n i))
    (fun i => List.finRange (n i)) (fun _ j => encodeNat j.val) f c _ h hc
  simpa only [enumeration] using listRange n (fun _ => encodeNat) hn (params_spec x n).1

theorem found {k : ℕ} (f : Fin k → Bool) (d : Fin k) :
    let a := (List.finRange k).find? f
    a = if f (a.getD d) then some (a.getD d) else none := by
  dsimp only
  cases e : (List.finRange k).find? f with
  | some i => simp [List.find?_some e]
  | none => simp [List.find?_eq_none.mp e d (List.mem_finRange d)]

def pivot {n : ℕ} (M : Mat n n) (c : Fin n) :=
  ((List.finRange n).find? (fun i => decide (c.val ≤ i.val) && M i c)).getD c

theorem locate (hn : NatTime x n) (h : MT x M) (hc : IT x c) :
    IT x (fun i => pivot (M i) (c i)) := by
  apply find hn hc (fun i j => decide ((c i).val ≤ j.val) && M i j (c i))
  exact logic (· && ·) _ _ (leTime (up n hc) (pos x n))
    (cell (n := fun p : Pos n => n p.1) (M := fun p => M p.1)
      (b := fun p => c p.1) (up n h) (pos x n) (up n hc))

end ProjectedCensusFV2PivotScan

#print axioms ProjectedCensusFV2PivotScan.env
#print axioms ProjectedCensusFV2PivotScan.up
#print axioms ProjectedCensusFV2PivotScan.pos
#print axioms ProjectedCensusFV2PivotScan.find
#print axioms ProjectedCensusFV2PivotScan.found
#print axioms ProjectedCensusFV2PivotScan.pivot
#print axioms ProjectedCensusFV2PivotScan.locate
