module
public import Research.Combinatorics.ProjectedCensusFV2EventualThreshold
public import Research.Combinatorics.ProjectedCensusFV2ArbitraryCover

/-! v2, alternative convention for computing exact arities.
The machine gets H in unary. Neither monotonicity nor a clock polynomial
in log H is needed. Keep the published real logarithm and eventual bound. -/
@[expose] public section
namespace CensusReview
open ProjectedCensusFV2Time ProjectedCensusFV2Transducer
open ProjectedCensusFV2Logarithm (growth threshold clock_iff)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2Bridge (answer)
open ProjectedCensusFV2Masks (ExactAt)
open ProjectedCensusFV2ExactMachine (ArityTime)
open ProjectedCensusFV2ExactEnumeration (HasExact)
open ProjectedCensusFV2Manuscript (Enumeration fromClock)
open ProjectedCensusFV2WitnessShortening (decision reconstructTime SearchTime)

def UnaryPadded (a : ℕ) :=
  ∃ K : ℕ → ℕ, ∃ N : ℕ, ArityTime K ∧
    (∃ c : ℝ, 0 < c ∧ ∀ H ≥ N, 1 ≤ K H ∧
      (K H : ℝ) ≤ c*(ProjectedCensusFV2Logarithm.log H)^a) ∧
    ∃ q k B, ∃ M : Table q k, Costed M B ∧
      ∀ H ≥ N, ExactAt H (K H) (fun i v => v i) (answer (comparator M B))

theorem adapt {a : ℕ} (h : UnaryPadded a) : HasExact a := by
  obtain ⟨K,N,t,⟨c,hc,g⟩,q,k,B,M,b,ok⟩ := h
  refine ⟨K,Nat.ceil c,N,q,k,B,M,t,?_,b,ok⟩
  intro H hH
  refine ⟨(g H hH).1,Nat.le_trans ?_ (growth c hc a H)⟩
  exact Nat.cast_le.mp ((g H hH).2.trans (Nat.le_ceil _))

theorem direct {a : ℕ} (ha : 1 ≤ a) (h : UnaryPadded a) :
    Enumeration a ∧ SearchTime a ∧
    ∀ L, NP L → ∃ D C, 0 < C ∧ Within (fun n => 2^threshold C a n) D ∧ Decides D L := by
  obtain ⟨q,k,A,M,e,l⟩ := ProjectedCensusFV2ExactEnumeration.machine a ha (adapt h)
  have t := reconstructTime e ha
  refine ⟨fromClock e l,t,?_⟩
  intro L hL
  obtain ⟨D,u,d⟩ := ProjectedCensusFV2Cook.quasi a ha (decision t) L hL
  obtain ⟨C,p,v⟩ := (clock_iff a D).mp u
  exact ⟨D,C,p,v,d⟩

theorem alternative (h : UnaryPadded 1) :
    Enumeration 1 ∧ SearchTime 1 ∧ P = NP := by
  obtain ⟨T,N,c,f,_,hf,ok⟩ := ProjectedCensusFV2ForcedSchedule.exactCase (adapt h)
  apply ProjectedCensusFV2ArbitraryCover.decoder hf N c
  intro m hm
  obtain ⟨p,b,v⟩ := ok m hm
  refine ⟨T m,p,b,?_⟩
  intro s fit z forced
  obtain ⟨l,e,u,i⟩ := v s fit
  exact ⟨l,e,u,i z forced⟩

end CensusReview

#print axioms CensusReview.adapt
#print axioms CensusReview.direct
#print axioms CensusReview.alternative
