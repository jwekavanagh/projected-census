module
public import Research.Combinatorics.ProjectedCensusFV2ListAccess

@[expose] public section
namespace ProjectedCensusFV2ListEmit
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

theorem range_eq (l : List Word) (f : Word → Word) :
    (List.range l.length).flatMap (fun j => f (l[j]?.getD [])) = l.flatMap f := by
  have e : (List.range l.length).map (fun j => l[j]?.getD []) = l := by
    apply List.ext_getElem
    · simp
    · intro i _ h
      simp [h]
  simpa only [List.flatMap_map,Function.comp_def] using congrArg (fun z => List.flatMap f z) e

def each (x : α → Word) (f : α → Word → Word) :=
  Poly (fun a : α × Word => entry (x a.1) ++ a.2) (fun a => f a.1 a.2)

theorem loop (l : α → List Word) (f : α → Word → Word)
    (h : Poly x (fun i => serialize (l i))) (hf : each x f) :
    Poly x (fun i => (l i).flatMap (f i)) := by
  let n := fun i => (l i).length
  let y := fun a : Index n => ((l a.val.1)[a.val.2]?).getD []
  let F := fun i (j : ℕ) => f i (((l i)[j]?).getD [])
  obtain ⟨j,z⟩ := params_spec x n
  have src := thenRun z (reindex h (fun a : Index n => a.val.1))
  have v := thenRun (concat j src) (ProjectedCensusFV2ListAccess.get
    (α := Index n) (fun a => l a.val.1) (fun a => a.val.2) (fun a => a.property))
  have g : Poly (params x n) y := by
    have e (a : Index n) : y a = (l a.val.1)[a.val.2]'a.property := by
      simp [y,List.getElem?_eq_getElem a.property]
    rw [funext e]
    exact v
  have u := generate n F (ProjectedCensusFV2ListScan.length l h) (thenRun (pair z g)
    (reindex hf (fun a : Index n => (a.val.1,y a))))
  simpa only [row,F,n,range_eq] using u

theorem mapBits (l : α → List Word) (f : α → Word → Bool)
    (h : Poly x (fun i => serialize (l i))) (hf : each x (fun i w => [f i w])) :
    Poly x (fun i => (l i).map (f i)) := by
  have e (i : α) : (l i).flatMap (fun w => [f i w]) = (l i).map (f i) := by
    induction l i <;> simp_all
  simpa only [e] using loop l (fun i w => [f i w]) h hf

theorem mapWords (l : α → List Word) (f : α → Word → Word)
    (h : Poly x (fun i => serialize (l i))) (hf : each x f) :
    Poly x (fun i => serialize ((l i).map (f i))) := by
  have u : each x (fun i w => emit (f i w)) :=
    concat (constant _ [true]) (thenRun hf (escape _))
  apply pack
  simpa only [data,List.flatMap_map,Function.comp_def] using loop l _ h u

end ProjectedCensusFV2ListEmit

#print axioms ProjectedCensusFV2ListEmit.range_eq
#print axioms ProjectedCensusFV2ListEmit.each
#print axioms ProjectedCensusFV2ListEmit.loop
#print axioms ProjectedCensusFV2ListEmit.mapBits
#print axioms ProjectedCensusFV2ListEmit.mapWords
