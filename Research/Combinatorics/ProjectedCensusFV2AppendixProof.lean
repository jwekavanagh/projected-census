module
public import Research.Combinatorics.ProjectedCensusFV2AppendixMachine
public import Research.Combinatorics.ProjectedCensusFV2ForcedSchedule
public import Research.Combinatorics.ProjectedCensusFV2Principal

@[expose] public section
namespace ProjectedCensusFV2AppendixProof
open ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2Logarithm (LogComparable growth)
open ProjectedCensusFV2Principal (PaddedModel PolynomialEnumeration)
open ProjectedCensusFV2WitnessShortening (SearchTime decision reconstructTime)
open ProjectedCensusFV2ForcedMachine (HasCover)
open ProjectedCensusFV2AppendixMachine (Promise machine)

theorem forced (h : LogComparable ∨ PaddedModel 1) : HasCover := by
  rcases h with h | ⟨K,N,t,⟨c,hc,g⟩,q,k,B,M,b,ok⟩
  · exact ProjectedCensusFV2ForcedSchedule.thresholdCase h
  apply ProjectedCensusFV2ForcedSchedule.exactCase
  refine ProjectedCensusFV2ArityBinary.exactInput K 1 (Nat.ceil c) N t ?_ b ok
  intro H h
  refine ⟨(g H h).1,Nat.le_trans ?_ (growth c hc 1 H)⟩
  exact Nat.cast_le.mp ((g H h).2.trans (Nat.le_ceil _))

theorem enumeration {N c : ℕ} {f : FunctionOnBits} (hf : Time 1 f) (ok : Promise f N c) :
    PolynomialEnumeration := by
  obtain ⟨g,⟨A,q,k,M,t⟩,_,s⟩ := machine hf ok
  have e : algorithm M 1 A = g := funext fun x => (t x).2
  exact ⟨q,k,A,M,fun _ _ _ => (t _).1,e.symm ▸ s⟩

theorem reconstruction (h : HasCover) : PolynomialEnumeration ∧ SearchTime 1 ∧ P = NP := by
  obtain ⟨T,N,c,f,_,hf,ok⟩ := h
  have E := enumeration (N := N) (c := c) hf (fun m hm => ⟨T m,ok m hm⟩)
  refine ⟨E,?_⟩
  obtain ⟨q,k,A,M,t⟩ := E
  have u := reconstructTime t le_rfl
  exact ⟨u,ProjectedCensusFV2Cook.collapse.mp (decision u)⟩

theorem alternative (h : LogComparable ∨ PaddedModel 1) :
    PolynomialEnumeration ∧ SearchTime 1 ∧ P = NP :=
  reconstruction (forced h)

end ProjectedCensusFV2AppendixProof

#print axioms ProjectedCensusFV2AppendixProof.forced
#print axioms ProjectedCensusFV2AppendixProof.enumeration
#print axioms ProjectedCensusFV2AppendixProof.reconstruction
#print axioms ProjectedCensusFV2AppendixProof.alternative
