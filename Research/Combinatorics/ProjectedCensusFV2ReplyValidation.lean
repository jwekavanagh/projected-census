module
public import Research.Combinatorics.ProjectedCensusFV2ProgramEncode

@[expose] public section
namespace ProjectedCensusFV2ReplyValidation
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
open ProjectedCensusFV2Envelope (parseList parseEntry reply_roundtrip clock clock_transfer exponent)
open ProjectedCensusFV2WireAPI (adapt readReply)
open ProjectedCensusFV8G (Verifier)

def step : Fin 5 → Bool → Fin 5 × Cell
  | 0,true => (1,none)
  | 0,false => (3,none)
  | 1,true => (2,none)
  | 1,false => (0,none)
  | 2,_ => (1,none)
  | 3,_ => (4,none)
  | 4,_ => (4,none)

def check := scan step (fun q => some (q == 3))

theorem skip (w t : Word) : check 1 (entry w ++ t) = check 0 t := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem valid (l : List Word) : check 0 (serialize l) = [true] := by
  induction l with
  | nil => rfl
  | cons w l ih => exact (skip w _).trans ih

theorem dead (w : Word) : check 4 w = [false] := by
  induction w with
  | nil => rfl
  | cons b w ih => exact ih

theorem sound (y : Word) :
    (check 0 y = [true] → ∃ l, y = serialize l) ∧
    (check 1 y = [true] → ∃ w l, y = entry w ++ serialize l) ∧
    (check 2 y = [true] → ∃ b w l, y = b :: (entry w ++ serialize l)) := by
  induction y with
  | nil => simp [check,scan]
  | cons b y ih =>
    refine ⟨?_,?_,?_⟩
    · cases b with
      | false =>
        intro h
        cases y with
        | nil => exact ⟨[],rfl⟩
        | cons b y =>
          change check 4 y = [true] at h
          simp [dead] at h
      | true =>
        intro h
        obtain ⟨w,l,rfl⟩ := ih.2.1 h
        exact ⟨w::l,rfl⟩
    · cases b with
      | false =>
        intro h
        obtain ⟨l,rfl⟩ := ih.1 h
        exact ⟨[],l,rfl⟩
      | true =>
        intro h
        obtain ⟨b,w,l,rfl⟩ := ih.2.2 h
        exact ⟨b::w,l,rfl⟩
    · intro h
      obtain ⟨w,l,rfl⟩ := ih.2.1 h
      exact ⟨b,w,l,rfl⟩

theorem boolean (q : Fin 5) (w : Word) : ∃ b, check q w = [b] := by
  induction w generalizing q with
  | nil => exact ⟨_,rfl⟩
  | cons b w ih =>
    obtain ⟨d,h⟩ := ih (step q b).1
    refine ⟨d,?_⟩
    have e : (step q b).2 = none := by fin_cases q <;> cases b <;> rfl
    unfold check at *
    rw [scan,e,h]
    rfl

end ProjectedCensusFV2ReplyValidation

#print axioms ProjectedCensusFV2ReplyValidation.step
#print axioms ProjectedCensusFV2ReplyValidation.check
#print axioms ProjectedCensusFV2ReplyValidation.skip
#print axioms ProjectedCensusFV2ReplyValidation.valid
#print axioms ProjectedCensusFV2ReplyValidation.dead
#print axioms ProjectedCensusFV2ReplyValidation.sound
#print axioms ProjectedCensusFV2ReplyValidation.boolean
