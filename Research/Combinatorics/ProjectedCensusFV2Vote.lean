module
public import Research.Combinatorics.ProjectedCensusFV2WordTest

@[expose] public section
namespace ProjectedCensusFV2Vote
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

theorem mono (l : List Word) (p q : Word → Bool)
    (h : ∀ w, p w = true → q w = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => exact le_rfl
  | cons w l ih =>
    have := h w
    cases a : p w <;> cases b : q w <;> simp [a,b] at * <;> omega

theorem strict (l : List Word) (p q : Word → Bool)
    (h : ∀ w, p w = true → q w = true) (z : Word) (hz : z ∈ l)
    (a : p z = false) (b : q z = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => contradiction
  | cons w l ih =>
    rcases List.mem_cons.mp hz with rfl | hz
    · simpa [a,b] using mono l p q h
    · have t := ih hz
      have := h w
      cases u : p w <;> cases v : q w <;> simp [u,v] at * <;> omega

variable (sel : Word → Word → Word)

def wins (z y : Word) := !(decide (sel z y = y))

def guess (l : List Word) (n : ℕ) (z : Word) := decide (n ≤ (l.filter (wins sel z)).length)

theorem cutoff (l : List Word) (A : Word → Prop) [DecidablePred A] (h : Selects A sel) :
    ∃ n ≤ l.length, ∀ z ∈ l, guess sel l n z = decide (A z) := by
  let neg := fun y => decide (¬A y)
  refine ⟨(l.filter neg).length,List.length_filter_le _ _,fun z hz => ?_⟩
  by_cases a : A z
  · have u : ∀ y, neg y = true → wins sel z y = true := by
      intro y b
      have v := (h z y).2 (.inl a)
      have ne : sel z y ≠ y := by
        intro e; rw [e] at v; simp [neg,v] at b
      simp [wins,ne]
    simp [guess,a,mono l _ _ u]
  · have u : ∀ y, wins sel z y = true → neg y = true := by
      intro y b
      have ne : sel z y ≠ y := by simpa [wins] using b
      have e := (h z y).1.resolve_right ne
      exact decide_eq_true fun c => a (e ▸ (h z y).2 (.inr c))
    have e : sel z z = z := (h z z).1.elim id id
    have v := strict l _ _ u z hz (by simp [wins,e]) (by simp [neg,a])
    simp [guess,a,not_le.mpr v]

def vectors (r : Reduction Word Word) (xs : List Word) :=
  let l := xs.flatMap r.queries
  (List.range (l.length+1)).map fun n => xs.map (evaluate r (guess sel l n))

theorem listed (r : Reduction Word Word) (xs : List Word) (A : Word → Prop) [DecidablePred A]
    (h : Selects A sel) :
    xs.map (evaluate r (fun z => decide (A z))) ∈ vectors sel r xs := by
  obtain ⟨n,le,e⟩ := cutoff sel (xs.flatMap r.queries) A h
  refine List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),?_⟩
  apply List.map_congr_left
  intro w hw
  unfold evaluate
  exact congrArg (r.rule w) (List.map_congr_left fun z hz =>
    e _ (List.mem_flatMap.mpr ⟨w,hw,hz⟩))

end ProjectedCensusFV2Vote

#print axioms ProjectedCensusFV2Vote.mono
#print axioms ProjectedCensusFV2Vote.strict
#print axioms ProjectedCensusFV2Vote.wins
#print axioms ProjectedCensusFV2Vote.guess
#print axioms ProjectedCensusFV2Vote.cutoff
#print axioms ProjectedCensusFV2Vote.vectors
#print axioms ProjectedCensusFV2Vote.listed
