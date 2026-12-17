module
public import Research.Combinatorics.ProjectedCensusFV2ReplyValidation

@[expose] public section
namespace ProjectedCensusFV2ReplyTime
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
open ProjectedCensusFV2ReplyValidation (step check sound valid boolean)

theorem entry_eq (w t y : Word) (h : parseEntry y = some (w,t)) : y = entry w ++ t := by
  match y with
  | false::tail => simp [parseEntry] at h; obtain ⟨rfl,rfl⟩ := h; rfl
  | true::b::tail =>
    rw [parseEntry] at h
    cases e : parseEntry tail with
    | none => simp [e] at h
    | some p =>
      rcases p with ⟨u,v⟩
      simp [e] at h
      obtain ⟨rfl,rfl⟩ := h
      rw [entry_eq _ _ tail e]
      rfl
  | [] | [true] => simp [parseEntry] at h
termination_by y.length

theorem list_eq (fuel : ℕ) (y : Word) (l : List Word) (h : parseList fuel y = some l) :
    y = serialize l := by
  match fuel,y with
  | _,[false] => simp [parseList] at h; subst l; rfl
  | fuel+1,true::tail =>
    rw [parseList] at h
    cases e : parseEntry tail with
    | none => simp [e] at h
    | some p =>
      rcases p with ⟨w,t⟩
      cases u : parseList fuel t with
      | none => simp [e,u] at h
      | some ws =>
        simp [e,u] at h
        subst l
        rw [entry_eq _ _ _ e,list_eq fuel t ws u]
        rfl
  | _,[] | _,false::_::_ | 0,true::_ => simp [parseList] at h
termination_by fuel

def ok (w : Word) := decide (check 0 w = [true])

theorem normalize (w : Word) :
    serialize (readReply w) = if ok w then w else [false] := by
  by_cases h : check 0 w = [true]
  · obtain ⟨l,rfl⟩ := (sound w).1 h
    simp only [ok,h,decide_true,ite_true,readReply,
      reply_roundtrip l _ (reply_count l),Option.getD_some]
  · unfold readReply
    cases e : parseList w.length w with
    | none => simp [ok,h,serialize]
    | some l => exact (h ((congrArg (check 0) (list_eq _ _ _ e)).trans (valid l))).elim

theorem time {w : α → Word} (h : Poly x w) :
    Poly x (fun i => serialize (readReply (w i))) := by
  have t : Time 1 (check 0) := ProjectedCensusFV2Stream.linear _ _ _ [0,1,2,3,4]
    (by intro q; fin_cases q <;> decide)
  have e (w : Word) : check 0 w = [ok w] := by
    obtain ⟨b,p⟩ := boolean 0 w
    unfold ok
    rw [p]
    cases b <;> rfl
  have a := thenRun h (applyTime _ t)
  simp only [e] at a
  simp only [normalize]
  exact conditional a h (constant _ _)

end ProjectedCensusFV2ReplyTime

#print axioms ProjectedCensusFV2ReplyTime.entry_eq
#print axioms ProjectedCensusFV2ReplyTime.list_eq
#print axioms ProjectedCensusFV2ReplyTime.ok
#print axioms ProjectedCensusFV2ReplyTime.normalize
#print axioms ProjectedCensusFV2ReplyTime.time
