module
public import Research.Combinatorics.ProjectedCensusFV2VoteList

@[expose] public section
namespace ProjectedCensusFV2Avoid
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

def matchesBit (b : Bool) (w : Word) := decide (w.headD false = b)
def keep (b : Bool) (l : List Word) := (l.filter (matchesBit b)).map List.tail
def bit (l : List Word) := decide ((keep true l).length ≤ (keep false l).length)

def next (p : Word × List Word) := (p.1 ++ [bit p.2], keep (bit p.2) p.2)

def path (l : List Word) : ℕ → Word × List Word
  | 0 => ([],l)
  | n+1 => next (path l n)

theorem sum (l : List Word) : (keep true l).length + (keep false l).length = l.length := by
  unfold keep
  simp only [List.length_map]
  induction l with
  | nil => rfl
  | cons w l ih =>
    have a : matchesBit true w = w.headD false := by simp [matchesBit]
    have b : matchesBit false w = !(w.headD false) := by simp [matchesBit]
    cases h : w.headD false <;> simp only [List.filter_cons,a,b,h] <;> simp <;> omega

theorem halves (l : List Word) : 2*(keep (bit l) l).length ≤ l.length := by
  have := sum l
  unfold bit
  by_cases e : (keep true l).length ≤ (keep false l).length <;> simp [e] <;> omega

theorem length (l : List Word) (n : ℕ) : (path l n).1.length = n := by
  induction n <;> simp_all [path,next]

theorem shrinks (l : List Word) (n : ℕ) : 2^n*(path l n).2.length ≤ l.length := by
  induction n with
  | zero => simp [path]
  | succ n ih =>
    rw [path,pow_succ,Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ (halves (path l n).2)).trans ih

theorem retained (l : List Word) (n : ℕ) (z : Word)
    (h : (path l n).1 ++ z ∈ l) : z ∈ (path l n).2 := by
  induction n generalizing z with
  | zero => exact h
  | succ n ih =>
    simp only [path,next,List.append_assoc,List.singleton_append] at h ⊢
    exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ih _ h,by simp [matchesBit]⟩,rfl⟩

theorem missing (l : List Word) (n : ℕ) (h : l.length < 2^n) : (path l n).1 ∉ l := by
  intro e
  have u := retained l n [] (by simpa using e)
  have pos : 1 ≤ (path l n).2.length := List.length_pos_of_mem u
  have v := (Nat.mul_le_mul_left (2^n) pos).trans (shrinks l n)
  rw [Nat.mul_one] at v
  omega

end ProjectedCensusFV2Avoid

#print axioms ProjectedCensusFV2Avoid.matchesBit
#print axioms ProjectedCensusFV2Avoid.keep
#print axioms ProjectedCensusFV2Avoid.bit
#print axioms ProjectedCensusFV2Avoid.next
#print axioms ProjectedCensusFV2Avoid.path
#print axioms ProjectedCensusFV2Avoid.sum
#print axioms ProjectedCensusFV2Avoid.halves
#print axioms ProjectedCensusFV2Avoid.length
#print axioms ProjectedCensusFV2Avoid.shrinks
#print axioms ProjectedCensusFV2Avoid.retained
#print axioms ProjectedCensusFV2Avoid.missing
