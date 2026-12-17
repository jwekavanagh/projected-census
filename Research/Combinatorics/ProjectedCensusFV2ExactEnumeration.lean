module
public import Research.Combinatorics.ProjectedCensusFV2ExactMachine
public import Research.Combinatorics.ProjectedCensusFV2ThresholdEnumeration

@[expose] public section
namespace ProjectedCensusFV2ExactEnumeration
open ProjectedCensusFV2Envelope (serialize bits reply_count reply_roundtrip)
open ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2WireCodec (Word encode)
open ProjectedCensusFV2WireAPI (Singleton readReply)
open ProjectedCensusFV2Bridge (arity answer coordinates translate)
open ProjectedCensusFV2Flip (HasComparator)
open ProjectedCensusFV2Logarithm (threshold growth clock_iff)
open ProjectedCensusFV2TupleClock (comparator)
open ProjectedCensusFV2LayerSpec (resultList included)
open ProjectedCensusFV2ThresholdEnumeration (Lists)
open ProjectedCensusFV2Masks (threshold_adapter)
open ProjectedCensusFV8G (Verifier)

open ProjectedCensusFV2Bridge (common)
open ProjectedCensusFV2TaggedTime (tagged same)
open ProjectedCensusFV2ExactMachine (ArityTime implement)
open ProjectedCensusFV2Masks (ExactAt Excludes envelope)
open ProjectedCensusFV2TupleClock (Costed)

def HasExact (a : ℕ) :=
  ∃ (K : ℕ → ℕ) (A N q k B : ℕ) (M : Table q k),
    ArityTime K ∧ (∀ H ≥ N, 1 ≤ K H ∧ K H ≤ A*bits H^a) ∧ Costed M B ∧
    ∀ H ≥ N, ExactAt H (K H) (fun i v => v i) (answer (comparator M B))

theorem exactCase (a : ℕ) (ha : 1 ≤ a) (h : HasExact a) :
    ∃ f, Time a f ∧ Lists f ∧ Singleton f := by
  obtain ⟨K,A,N,q,k,B,M,kt,g,cost,correct⟩ := h
  obtain ⟨L,le,_,good⟩ := ProjectedCensusFV2Plan.exact_spec M K A a B N g correct
  obtain ⟨f,t,e⟩ := implement cost K A a L ha kt (fun H hH => g H (le.trans hH))
  refine ⟨f,t,?_,?_⟩
  · intro s d _
    refine ⟨_,e s d,?_,?_⟩
    · intro w hw
      simp only [resultList,ProjectedCensusFV2SortedGrow.ordered,Finset.mem_sort] at hw
      exact ProjectedCensusFV2E.decode_width _ _ _ hw
    · rintro rfl
      simp [resultList,ProjectedCensusFV2SortedGrow.ordered,ProjectedCensusFV2E.decode]
  · intro s d hd z hz unique
    rw [e,readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some]
    have big : N ≤ common L s := by unfold common; omega
    refine included s _ _ (g _ big).1 (translate _ _ _ ?_) d hd z hz unique
    intro xs len sizes
    rw [same]
    exact good s xs len sizes

theorem quantitative (a : ℕ) (ha : 1 ≤ a) (h : HasExact a) :
    ∃ f C, 0 < C ∧ Within (fun n => 2^threshold C a n) f ∧ Lists f ∧ Singleton f := by
  obtain ⟨f,t,l,s⟩ := exactCase a ha h
  obtain ⟨C,pos,u⟩ := (clock_iff a f).mp t
  exact ⟨f,C,pos,u,l,s⟩

theorem machine (a : ℕ) (ha : 1 ≤ a) (h : HasExact a) :
    ∃ q k A, ∃ M : Table q k, Enumerates M a A ∧ Lists (algorithm M a A) := by
  obtain ⟨f,⟨A,q,k,M,t⟩,l,s⟩ := exactCase a ha h
  have e : algorithm M a A = f := funext fun x => (t x).2
  exact ⟨q,k,A,M,⟨fun _ _ _ => (t _).1,e.symm ▸ s⟩,e.symm ▸ l⟩

end ProjectedCensusFV2ExactEnumeration

#print axioms ProjectedCensusFV2ExactEnumeration.HasExact
#print axioms ProjectedCensusFV2ExactEnumeration.exactCase
#print axioms ProjectedCensusFV2ExactEnumeration.quantitative
#print axioms ProjectedCensusFV2ExactEnumeration.machine
