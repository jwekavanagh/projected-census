module
public import Research.Combinatorics.ProjectedCensusFV2Clauses

/-! SAT membership in NP for the checked syntax. Arbitrary inputs to
the verifier halt, and every accepting certificate has the declared width. -/
@[expose] public section
namespace ProjectedCensusFV2SATinNP
open ProjectedCensusFV2Transducer ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Envelope (entry)
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G
open ProjectedCensusFV2Masks (indexed SAT formula_roundtrip)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2Reader ProjectedCensusFV2Headers ProjectedCensusFV2Clauses
open ProjectedCensusFV2Time
open ProjectedCensusFV2Original (checked_complete checked_sound witness_sat)

def verifier (x : Word) := (endState (state .raw x [] [])).out.reverse

theorem linear : Within (fun n => 50*n+12) verifier := by
  refine ⟨_,_,machine,fun x => ?_⟩
  let s := state .raw x [] []
  have ht : rank s = 50*x.length+12 := by simp [rank,s,state]
  exact finish program .raw labels complete x (endState s) _
    ⟨rank s,ht.le,rfl⟩ (stopped s _ le_rfl)

theorem polynomial_time : Time 1 verifier := by
  exact (polynomial _).mpr ⟨50,1,enlarge _ _ _ linear (by intro n; rw [pow_one]; omega)⟩

theorem verified (x w : Word) :
    verifier (entry x ++ w) = [true] ↔ ValidWitness x w := check x w

theorem witness (x : Word) :
    SAT x ↔ ∃ w : Word, w.length ≤ x.length ∧ verifier (entry x ++ w) = [true] := by
  constructor
  · intro h
    obtain ⟨v,hv,w,hw⟩ := checked_complete x h
    obtain ⟨hn,_,accept⟩ := checked_sound x v hv
    exact ⟨w,hw.1.trans_le hn,(verified _ _).mpr (accept _ hw)⟩
  · rintro ⟨w,_,hw⟩
    exact witness_sat x w ((verified x w).mp hw)

theorem membership : NP SAT := by
  refine ⟨1,verifier,polynomial_time,fun x => ?_⟩
  constructor
  · intro h
    obtain ⟨w,le,hw⟩ := (witness x).mp h
    exact ⟨w,by rw [pow_one]; omega,hw⟩
  · rintro ⟨w,_,hw⟩
    exact witness_sat x w ((verified x w).mp hw)

theorem decision (eq : P = NP) : P SAT := eq.symm ▸ membership

end ProjectedCensusFV2SATinNP

#print axioms ProjectedCensusFV2SATinNP.verifier
#print axioms ProjectedCensusFV2SATinNP.linear
#print axioms ProjectedCensusFV2SATinNP.polynomial_time
#print axioms ProjectedCensusFV2SATinNP.verified
#print axioms ProjectedCensusFV2SATinNP.witness
#print axioms ProjectedCensusFV2SATinNP.membership
#print axioms ProjectedCensusFV2SATinNP.decision
