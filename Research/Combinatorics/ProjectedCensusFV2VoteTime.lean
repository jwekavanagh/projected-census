module
public import Research.Combinatorics.ProjectedCensusFV2Vote

@[expose] public section
namespace ProjectedCensusFV2VoteTime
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
open ProjectedCensusFV2Selector (Reduction Selects evaluate)
open ProjectedCensusFV2Choice (PolyBinary)
open ProjectedCensusFV2Vote

theorem binary {f : Word → Word → Word} (h : PolyBinary f) {y z : α → Word}
    (a : Poly x y) (b : Poly x z) : Poly x (fun i => f (y i) (z i)) := by
  obtain ⟨g,t,e⟩ := h
  simpa only [e] using thenRun (pair a b) (applyTime _ t)

variable {sel : Word → Word → Word}

theorem points (t : PolyBinary sel) {y z : α → Word}
    (a : Poly x y) (b : Poly x z) : Poly x (fun i => [wins sel (y i) (z i)]) :=
  negate (thenRun (pair (binary t a b) b)
    (ProjectedCensusFV2WordTest.eq (fun i => sel (y i) (z i)) z))

theorem guessTime (t : PolyBinary sel) (l : α → List Word) (n : α → ℕ) (z : α → Word)
    (hl : Poly x (fun i => serialize (l i))) (hn : Poly x (fun i => encodeNat (n i)))
    (hz : Poly x z) : Poly x (fun i => [guess sel (l i) (n i) (z i)]) := by
  have u := filtered l (fun i => wins sel (z i)) hl (points t (environment hz) (element x))
  exact below hn (ProjectedCensusFV2ListScan.length _ u)

variable {r : Reduction Word Word}

theorem evaluateTime (t : PolyBinary sel)
    (hq : Time 1 (fun w => serialize (r.queries w)))
    (hr : PolyBinary (fun w a => [r.rule w a]))
    (l : α → List Word) (n : α → ℕ) (z : α → Word)
    (hl : Poly x (fun i => serialize (l i))) (hn : Poly x (fun i => encodeNat (n i)))
    (hz : Poly x z) :
    Poly x (fun i => [evaluate r (guess sel (l i) (n i)) (z i)]) := by
  have u := thenRun hz (applyTime _ hq)
  have v := mapBits (fun i => r.queries (z i)) (fun i => guess sel (l i) (n i)) u
    (guessTime t (fun a : α × Word => l a.1) (fun a => n a.1) Prod.snd
      (environment hl) (environment hn) (element x))
  exact binary hr hz v

theorem queriesTime (hq : Time 1 (fun w => serialize (r.queries w)))
    (l : α → List Word) (h : Poly x (fun i => serialize (l i))) :
    Poly x (fun i => serialize ((l i).flatMap r.queries)) := by
  have u := loop l (fun _ w => data (r.queries w)) h
    (strip (fun a : α × Word => r.queries a.2) (thenRun (element x) (applyTime _ hq)))
  apply pack
  simpa only [data,List.flatMap_assoc] using u

theorem roundTime (t : PolyBinary sel)
    (hq : Time 1 (fun w => serialize (r.queries w)))
    (hr : PolyBinary (fun w a => [r.rule w a]))
    (xs : α → List Word) (n : α → ℕ)
    (h : Poly x (fun i => serialize (xs i))) (hn : Poly x (fun i => encodeNat (n i))) :
    Poly x (fun i => (xs i).map (evaluate r (guess sel ((xs i).flatMap r.queries) (n i)))) :=
  mapBits xs _ h (evaluateTime t hq hr (fun a : α × Word => (xs a.1).flatMap r.queries)
    (fun a => n a.1) Prod.snd (environment (queriesTime hq xs h)) (environment hn) (element x))

end ProjectedCensusFV2VoteTime

#print axioms ProjectedCensusFV2VoteTime.binary
#print axioms ProjectedCensusFV2VoteTime.points
#print axioms ProjectedCensusFV2VoteTime.guessTime
#print axioms ProjectedCensusFV2VoteTime.evaluateTime
#print axioms ProjectedCensusFV2VoteTime.queriesTime
#print axioms ProjectedCensusFV2VoteTime.roundTime
