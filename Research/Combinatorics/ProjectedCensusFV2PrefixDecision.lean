module
public import Research.Combinatorics.ProjectedCensusFV2PreCheck

@[expose] public section
namespace ProjectedCensusFV2PrefixDecision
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

def Correct (D : Word → Bool) :=
  ∀ (s : Verifier) d (p : Word), D (request s d p) = true ↔ feasible s p.length p

theorem suffix (s : Verifier) (d : ℕ) (p : Word) :
    feasible s p.length p ↔ ∃ z : Word, z.length ≤ ((request s d p).length+2)^1 ∧
      Accept s.n s.o s.gs (p ++ z) := by
  constructor
  · rintro ⟨w,hw,h⟩
    have len := hw.1
    have u := (codec s d []).2.1
    refine ⟨w.drop p.length,?_,?_⟩
    · rw [request,List.length_append,ProjectedCensusFV2TupleClock.entry_length,List.length_drop,pow_one]
      omega
    · have e := List.take_append_drop p.length w
      rw [h] at e
      rw [e]
      exact hw
  · rintro ⟨z,_,h⟩
    exact ⟨p ++ z,h,List.take_left⟩

theorem decision (eq : P = NP) :
    ∃ D : Word → Bool, Time 1 (fun x => [D x]) ∧ Correct D := by
  obtain ⟨V,t,h⟩ := ProjectedCensusFV2PreCheck.checker
  let L : Language := fun x => ∃ z : Word, z.length ≤ (x.length+2)^1 ∧ V (entry x ++ z) = [true]
  have hp : NP L := ⟨1,V,t,fun x => Iff.rfl⟩
  rw [← eq] at hp
  obtain ⟨f,hf,hL⟩ := hp
  let D := fun x => (f x).headD false
  have out (x : Word) : f x = [D x] ∧ (D x = true ↔ L x) := by
    obtain ⟨b,e,v⟩ := hL x
    unfold D
    rw [e]
    exact ⟨rfl,v⟩
  refine ⟨D,(funext fun x => (out x).1) ▸ hf,fun s d p => ?_⟩
  rw [(out _).2,suffix s d p]
  exact exists_congr fun z => and_congr_right fun _ => h s d p z

end ProjectedCensusFV2PrefixDecision

#print axioms ProjectedCensusFV2PrefixDecision.Correct
#print axioms ProjectedCensusFV2PrefixDecision.suffix
#print axioms ProjectedCensusFV2PrefixDecision.decision
