module
public import Research.Combinatorics.ProjectedCensusFV2ThresholdMachine
public import Research.Combinatorics.ProjectedCensusFV2Logarithm

@[expose] public section
namespace ProjectedCensusFV2ThresholdEnumeration
open ProjectedCensusFV2Envelope (serialize bits clock reply_count reply_roundtrip)
open ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2WireCodec (Word encode)
open ProjectedCensusFV2WireAPI (Singleton readReply)
open ProjectedCensusFV2Bridge (decoder arity answer)
open ProjectedCensusFV2Flip (HasComparator)
open ProjectedCensusFV2Logarithm (threshold LogComparable growth clock_iff)
open ProjectedCensusFV2TupleClock (comparator)
open ProjectedCensusFV2DecodeSize (live finalList card)
open ProjectedCensusFV2ReplyTable (answers)
open ProjectedCensusFV8G (Verifier)

def Lists (f : Word → Word) :=
  ∀ (s : Verifier) (d : ℕ), d ≤ s.n → ∃ l : List Word,
    f (encode s d) = serialize l ∧ (∀ w ∈ l, List.length w = d) ∧ (d = 0 → l = [[]])

theorem thresholdCase (a : ℕ) (ha : 1 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : HasComparator (threshold c a)) :
    ∃ f, Time a f ∧ Lists f ∧ Singleton f := by
  obtain ⟨q,k,B,M,cost,correct⟩ := h
  let A := Nat.ceil c
  let C := comparator M B
  obtain ⟨f,t,e⟩ := ProjectedCensusFV2ThresholdMachine.implement cost A a ha
  have cover := (ProjectedCensusFV2Bridge.threshold C _ A a (growth c hc a) correct).1
  refine ⟨f,t,?_,?_⟩
  · intro s d _
    refine ⟨live s d (arity A a s) C d,?_,?_,?_⟩
    · rw [e,finalList]; rfl
    · intro w hw
      simp only [live,ProjectedCensusFV2SortedGrow.ordered,Finset.mem_sort] at hw
      exact ProjectedCensusFV2E.decode_width _ _ _ hw
    · rintro rfl
      simp [live,ProjectedCensusFV2SortedGrow.ordered,ProjectedCensusFV2E.decode]
  · intro s d hd z hz unique
    rw [e]
    simpa only [readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some] using
      cover s d hd z hz unique

theorem quantitative (a : ℕ) (ha : 1 ≤ a) (c : ℝ) (hc : 0 < c)
    (h : HasComparator (threshold c a)) :
    ∃ f C, 0 < C ∧ Within (fun n => 2^threshold C a n) f ∧ Lists f ∧ Singleton f := by
  obtain ⟨f,t,l,s⟩ := thresholdCase a ha c hc h
  obtain ⟨C,pos,u⟩ := (clock_iff a f).mp t
  exact ⟨f,C,pos,u,l,s⟩

theorem principal (h : LogComparable) :
    ∃ q k A, ∃ M : Table q k, Enumerates M 1 A ∧ Lists (algorithm M 1 A) := by
  obtain ⟨c,hc,comp⟩ := h
  obtain ⟨f,⟨A,q,k,M,t⟩,l,s⟩ := thresholdCase 1 le_rfl c hc comp
  have e : algorithm M 1 A = f := funext fun x => (t x).2
  exact ⟨q,k,A,M,⟨fun _ _ _ => (t _).1,e.symm ▸ s⟩,e.symm ▸ l⟩

end ProjectedCensusFV2ThresholdEnumeration

#print axioms ProjectedCensusFV2ThresholdEnumeration.Lists
#print axioms ProjectedCensusFV2ThresholdEnumeration.thresholdCase
#print axioms ProjectedCensusFV2ThresholdEnumeration.quantitative
#print axioms ProjectedCensusFV2ThresholdEnumeration.principal
