module
public import Research.Combinatorics.ProjectedCensusFV2AppendixProof

@[expose] public section
namespace ProjectedCensusFV2Manuscript
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2Envelope (serialize reply_roundtrip reply_count clock)
open ProjectedCensusFV2WireAPI (readReply Singleton)
open ProjectedCensusFV2Masks (SAT feasible)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Principal (ThresholdModel PaddedModel)
open ProjectedCensusFV2Logarithm (LogComparable threshold growth dominate)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2FirstWitness (resultCode)

def Enumeration (a : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∃ q k, ∃ M : Table q k,
    ∀ (s : Verifier) d, d ≤ s.n →
      let x := encode s d
      let t := 2^threshold C a x.length
      Halted M t x ∧ ∃ l : List Word, result M t x = serialize l ∧
        (∀ w ∈ l, List.length w = d) ∧
        ∀ z, feasible s d z → (∀ y, feasible s d y → y = z) → z ∈ l

theorem toClock {a : ℕ} (h : Enumeration a) :
    ∃ q k A, ∃ M : Table q k, Enumerates M a A := by
  obtain ⟨C,p,q,k,M,hM⟩ := h
  have le (x : Word) : 2^threshold C a x.length ≤ clock a (Nat.ceil C) x.length :=
    Nat.pow_le_pow_right (by decide) (growth C p a _)
  refine ⟨q,k,Nat.ceil C,M,fun s d hd => (stable M _ _ _ (hM s d hd).1 (le _)).1,?_⟩
  intro s d hd z hz hu
  obtain ⟨t,l,e,_,ok⟩ := hM s d hd
  rw [algorithm,(stable M _ _ _ t (le _)).2,e,readReply,reply_roundtrip _ _ (reply_count _)]
  exact ok z hz hu

theorem fromClock {a A q k : ℕ} {M : Table q k} (h : Enumerates M a A)
    (l : ProjectedCensusFV2ThresholdEnumeration.Lists (algorithm M a A)) :
    Enumeration a := by
  refine ⟨(A:ℝ)*2^a+1,by positivity,q,k,M,?_⟩
  intro s d hd
  obtain ⟨xs,e,w,_⟩ := l s d hd
  obtain ⟨t,r⟩ := stable M _ _ _ (h.1 s d hd) (Nat.pow_le_pow_right (by decide)
    (dominate A a (encode s d).length))
  refine ⟨t,xs,r.trans e,w,?_⟩
  intro z hz hu
  have v := h.2 s d hd z hz hu
  rwa [e,readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some] at v

theorem comparator {a : ℕ} (ha : 1 ≤ a) (h : ThresholdModel a ∨ PaddedModel a) :
    Enumeration a := by
  have u : ∃ f C, 0 < C ∧ Within (fun n => 2^threshold C a n) f ∧
      ProjectedCensusFV2ThresholdEnumeration.Lists f ∧ Singleton f := by
    rcases h with ⟨c,p,h⟩ | ⟨K,N,t,⟨c,p,g⟩,q,k,B,M,b,ok⟩
    · exact ProjectedCensusFV2ThresholdEnumeration.quantitative a ha c p h
    exact ProjectedCensusFV2ArityBinary.published K a N ha t c p g b ok
  obtain ⟨f,C,p,⟨q,k,M,t⟩,l,s⟩ := u
  refine ⟨C,p,q,k,M,?_⟩
  intro v d hd
  obtain ⟨xs,e,w,_⟩ := l v d hd
  refine ⟨(t _).1,xs,(t _).2.trans e,w,?_⟩
  intro z hz hu
  have y := s v d hd z hz hu
  rwa [e,readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some] at y

end ProjectedCensusFV2Manuscript

#print axioms ProjectedCensusFV2Manuscript.Enumeration
#print axioms ProjectedCensusFV2Manuscript.toClock
#print axioms ProjectedCensusFV2Manuscript.fromClock
#print axioms ProjectedCensusFV2Manuscript.comparator
