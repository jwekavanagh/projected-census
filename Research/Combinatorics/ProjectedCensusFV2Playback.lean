module
public import Research.Combinatorics.ProjectedCensusFV2Calls

/-! Agreement on the issued tuples suffices at every depth. -/
@[expose] public section
namespace ProjectedCensusFV2Playback
open ProjectedCensusFV2Envelope ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
open ProjectedCensusFV2Masks ProjectedCensusFV2Bridge ProjectedCensusFV2DirectBounds
open ProjectedCensusFV2TupleClock
open ProjectedCensusFV2Explicit ProjectedCensusFV2Projection ProjectedCensusFV8G
open ProjectedCensusFV2ComparatorCost ProjectedCensusFV2Original ProjectedCensusFV2WireAPI
open ProjectedCensusFV2Fallback ProjectedCensusFV2Uniform ProjectedCensusFV2WireBounds
open ProjectedCensusFV2Plan ProjectedCensusFV2Exact ProjectedCensusFV2Hash
open ProjectedCensusFV2PrefixCost (counted counts)
open ProjectedCensusFV2Calls ProjectedCensusFV2E

theorem replay (s : Verifier) (d l : ℕ) (D : Data (dimension d l))
    (f g : Inputs → Coordinates l) (h : ∀ xs ∈ issue s d l D, f xs = g xs) :
    counted s d l D f = counted s d l D g := by
  let _ := D.field
  let p := coordinateProjection D.coords (dimension_bounds d l).1
  let R := fun u : Inputs → Coordinates l =>
    ProjectedCensusFV2Hash.replies D.index p (fun j i => u (queries s p readBit l j i))
  suffices ∀ n ≤ d, ProjectedCensusFV2PrefixCost.run (R f) n =
      ProjectedCensusFV2PrefixCost.run (R g) n from this d le_rfl
  intro n
  induction n with
  | zero => intro; rfl
  | succ j ih =>
    intro le
    have e : R f (j+1) = R g (j+1) := by
      simp only [R,ProjectedCensusFV2Hash.replies,Nat.succ_ne_zero,↓reduceIte]
      apply List.map_congr_left
      intro i hi
      have eq := h _ (List.mem_flatMap.mpr
        ⟨j,List.mem_range.mpr le,List.mem_map_of_mem hi⟩)
      exact congrArg (fun y => (_,y)) eq
    simp only [ProjectedCensusFV2PrefixCost.run,e,ih (by omega)]

variable {Q K : ℕ} (M : Table Q K)

def play (C : ℕ) (P : Plan) (s : Verifier) (d : ℕ) :=
  let ys := runAll M C P s d
  let f := fun xs => answer (saved ys) (P.prepare s xs)
  counted s d (P.length s) (parameters d (P.length s)) (coordinates (P.length s) f)

theorem play_eq (C : ℕ) (P : Plan) (s : Verifier) (d : ℕ) :
    play M C P s d = counted s d (P.length s) (parameters d (P.length s))
      (coordinates (P.length s) (answers M C P s)) := by
  apply replay
  intro xs hx
  have e := saved_eq M C P s d (P.prepare s xs) (List.mem_map_of_mem hx)
  funext i
  simp only [coordinates,answers,answer,e]

def listed (C : ℕ) (P : Plan) : CircuitList :=
  fun s d => (play M C P s d).1.sort (· ≤ ·)

theorem listed_eq (A a B C : ℕ) (P : Plan) (hp : Fits P A a B) :
    listed M C P = direct M C P := by
  funext s d
  rw [listed,play_eq]
  exact (ProjectedCensusFV2PrefixCost.direct s d _ (hp s).1.1 _).1

theorem accounting (C : ℕ) (P : Plan) (s : Verifier) (d : ℕ) :
    work M C P s d = ((tuples P s d).map (fee M C)).sum + (play M C P s d).2.2 := by
  rw [play_eq]
  rfl

end ProjectedCensusFV2Playback

#print axioms ProjectedCensusFV2Playback.replay
#print axioms ProjectedCensusFV2Playback.play
#print axioms ProjectedCensusFV2Playback.play_eq
#print axioms ProjectedCensusFV2Playback.listed
#print axioms ProjectedCensusFV2Playback.listed_eq
#print axioms ProjectedCensusFV2Playback.accounting
