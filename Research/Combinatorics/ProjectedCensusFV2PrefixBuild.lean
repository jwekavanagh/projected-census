module
public import Research.Combinatorics.ProjectedCensusFV2PrefixDecision

@[expose] public section
namespace ProjectedCensusFV2PrefixBuild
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
open ProjectedCensusFV8G (Verifier Accept)
open ProjectedCensusFV2BinaryEval (request)
open ProjectedCensusFV2Masks (feasible)

open ProjectedCensusFV2PrefixDecision
variable (D : Word → Bool) (s : Verifier) (d : ℕ)

def build : ℕ → Word
  | 0 => []
  | j+1 => let p := build j
           p ++ [!D (request s d (p ++ [false]))]

theorem size (j : ℕ) : (build D s d j).length = j := by
  induction j <;> simp_all [build]

theorem live (h : Correct D) (j : ℕ) (hj : j ≤ s.n)
    (sat : ∃ w, Accept s.n s.o s.gs w) : feasible s j (build D s d j) := by
  induction j with
  | zero =>
    obtain ⟨w,hw⟩ := sat
    exact ⟨w,hw,rfl⟩
  | succ j ih =>
    obtain ⟨w,hw,hx⟩ := ih (by omega)
    have lt : j < w.length := by rw [hw.1]; omega
    let p := build D s d j
    have e : D (request s d (p ++ [false])) = true ↔ feasible s (j+1) (p ++ [false]) := by
      rw [h,List.length_append,List.length_singleton,show p.length = j from size D s d j]
    change feasible s (j+1) (p ++ [!D (request s d (p ++ [false]))])
    cases a : D (request s d (p ++ [false])) with
    | true => exact e.mp a
    | false =>
      have t := List.take_succ_eq_append_getElem lt
      rw [hx] at t
      cases b : w[j] with
      | true => exact ⟨w,hw,by rw [t,b]; rfl⟩
      | false =>
        have := e.mpr ⟨w,hw,by rw [t,b]⟩
        exact (Bool.false_ne_true (a.symm.trans this)).elim

def state (j : ℕ) := request s d (build D s d j)

def flip := scan (fun (_ : Unit) b => ((),some (!b))) (fun _ => none) ()

theorem advance (h : Time 1 (fun x => [D x])) (s : α → Verifier) (d j : α → ℕ) :
    Poly (fun i => state D (s i) (d i) (j i)) (fun i => state D (s i) (d i) (j i+1)) := by
  let src := fun i => state D (s i) (d i) (j i)
  have q := concat (ident src) (constant src [false])
  have f : Time 1 flip := ProjectedCensusFV2Stream.linear _ _ _ [()] (by simp)
  have a := thenRun q (applyTime _ h)
  have b : Poly src (fun i => [!D (src i ++ [false])]) := thenRun a (applyTime _ f)
  simpa only [src,state,request,build,List.append_assoc] using concat (ident src) b

theorem compute (h : Time 1 (fun x => [D x])) (s : α → Verifier) (d : α → ℕ) :
    Poly (fun i => encode (s i) (d i)) (fun i => build D (s i) (d i) (d i)) := by
  let src := fun i => encode (s i) (d i)
  have n := (ProjectedCensusFV2CircuitHeader.header s d (ident src)).2.1
  have init : Poly src (fun i => state D (s i) (d i) 0) := by
    simpa only [state,request,build,List.append_nil] using escape src
  have loop := bounded d (fun i => state D (s i) (d i)) input
    (by
      intro i j hj
      change _ ≤ (encodeNat (d i) ++ state D (s i) (d i) 0).length
      simp only [state,request,List.length_append,size,encodeNat,List.length_replicate,
        List.length_singleton]
      omega)
    (advance (α := {a : α × ℕ // a.2 < d a.1}) D h (fun a => s a.val.1)
      (fun a => d a.val.1) (fun a => a.val.2))
  exact thenRun (thenRun (concat n init) loop) (second src _)

end ProjectedCensusFV2PrefixBuild

#print axioms ProjectedCensusFV2PrefixBuild.build
#print axioms ProjectedCensusFV2PrefixBuild.size
#print axioms ProjectedCensusFV2PrefixBuild.live
#print axioms ProjectedCensusFV2PrefixBuild.state
#print axioms ProjectedCensusFV2PrefixBuild.flip
#print axioms ProjectedCensusFV2PrefixBuild.advance
#print axioms ProjectedCensusFV2PrefixBuild.compute
