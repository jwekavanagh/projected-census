module
public import Research.Combinatorics.ProjectedCensusFV2Published

@[expose] public section
namespace ProjectedCensusFV2ArbitraryCover
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2Envelope (serialize reply_roundtrip reply_count clock)
open ProjectedCensusFV2WireAPI (readReply Singleton)
open ProjectedCensusFV2Masks (SAT feasible)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Principal (ThresholdModel PaddedModel)
open ProjectedCensusFV2Logarithm (LogComparable threshold growth dominate)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2FirstWitness (resultCode)

open ProjectedCensusFV2ForcedMachine (request Valid)
open ProjectedCensusFV2ForcedBits (stream packet Batch Fits Forced)
open ProjectedCensusFV2CoverReply (call)
open ProjectedCensusFV2Appendix (cap)
open ProjectedCensusFV2Short (bound)
open ProjectedCensusFV2FieldWire (word)
open ProjectedCensusFV2Search (Bits)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2LongField (Dim Ready)
open ProjectedCensusFV2BitTab
open ProjectedCensusFV2Envelope (entry)
open ProjectedCensusFV2WordOps (element environment)
open ProjectedCensusFV2ListEmit (mapWords)
open ProjectedCensusFV2Manuscript (Enumeration fromClock)
open ProjectedCensusFV2WitnessShortening (reconstructTime decision)

/-- Only promises the right list when every side predicate forces its bit. -/
def Good (f : FunctionOnBits) (m t : ℕ) :=
  ∀ s : Batch t, (∀ i, Fits m i.val (s i)) → ∀ z, Forced s z →
    ∃ l : List (Bits t), f (request m s) = serialize (l.map word) ∧ l.length ≤ cap t ∧ z ∈ l

def sanitize (f : FunctionOnBits) (m : ℕ) {t : ℕ} (s : Batch t) :=
  (call f m s).take (cap t)

theorem sound {f : FunctionOnBits} {m t : ℕ} (ok : Good f m t)
    (s : Batch t) (fit : ∀ i, Fits m i.val (s i)) (z : Bits t) (forced : Forced s z) :
    z ∈ sanitize f m s := by
  obtain ⟨l,e,b,p⟩ := ok s fit z forced
  simp only [sanitize,call,e,readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some,
    List.map_map,Function.comp_def,ProjectedCensusFV2CoverReply.roundtrip]
  change z ∈ (l.map id).take (cap t)
  rwa [List.map_id,List.take_of_length_le b]

theorem time {α : Type} {f : FunctionOnBits} (hf : Time 1 f) (c : ℕ)
    (m t : α → ℕ) (s : (i : α) → Batch (t i))
    (pos : ∀ i, 0 < t i) (le : ∀ i, t i ≤ bound (m i) c) :
    Poly (fun i => request (m i) (s i)) (fun i => serialize ((sanitize f (m i) (s i)).map word)) := by
  let x := fun i => request (m i) (s i)
  obtain ⟨hm,hs⟩ := pieces m (fun i => stream (m i) (s i)) (ident x)
  have ht : NatTime x t := by
    simpa only [List.length_ofFn] using ProjectedCensusFV2ListScan.length
      (fun i => List.ofFn (fun j => packet (m i) j.val (s i j))) hs
  let D := fun i => (⟨t i,pos i⟩ : Dim)
  have h : Ready x D := ⟨ht,ProjectedCensusFV2LongTrial.alphabet c hm ht le⟩
  have v := ProjectedCensusFV2ReplyTime.time (thenRun (ident x) (applyTime _ hf))
  have u : Poly x (fun i => serialize ((call f (m i) (s i)).map word)) := by
    simp only [call,List.map_map,Function.comp_def]
    apply mapWords _ _ v
    exact ProjectedCensusFV2CoverReply.parse (t := fun i : α × Word => t i.1)
      (environment ht) (element x)
  have y := ProjectedCensusFV2PrefixSlice.takeList u (ProjectedCensusFV2RecoverTime.capTime h)
  simp only [← List.map_take] at y
  exact y

theorem normalize {f : FunctionOnBits} (hf : Time 1 f) (c : ℕ) :
    ∃ g, Time 1 g ∧ ∀ m t, 0 < t → t ≤ bound m c → Good f m t → Valid g m t := by
  let I := Σ p : {p : ℕ × ℕ // 0 < p.2 ∧ p.2 ≤ bound p.1 c}, Batch p.val.2
  obtain ⟨g,u,e⟩ := ProjectedCensusFV2Totalize.extend (time hf c
    (fun i : I => i.1.val.1) (fun i => i.1.val.2) (fun i => i.2)
    (fun i => i.1.property.1) (fun i => i.1.property.2))
  refine ⟨g,u,?_⟩
  intro m t pos le ok s fit
  exact ⟨sanitize f m s,e ⟨⟨(m,t),pos,le⟩,s⟩,by simp [sanitize],sound ok s fit⟩

theorem decoder {f : FunctionOnBits} (hf : Time 1 f) (N c : ℕ)
    (prom : ∀ m ≥ N, ∃ t, 0 < t ∧ t ≤ bound m c ∧ Good f m t) :
    Enumeration 1 ∧ ProjectedCensusFV2WitnessShortening.SearchTime 1 ∧ P = NP := by
  obtain ⟨g,u,v⟩ := normalize hf c
  have ok : ProjectedCensusFV2AppendixMachine.Promise g N c := by
    intro m hm
    obtain ⟨t,p,b,h⟩ := prom m hm
    exact ⟨t,p,b,v _ _ p b h⟩
  obtain ⟨y,⟨A,q,k,M,t⟩,l,s⟩ := ProjectedCensusFV2AppendixMachine.machine u ok
  have e : algorithm M 1 A = y := funext fun x => (t x).2
  have E : Enumerates M 1 A := ⟨fun _ _ _ => (t _).1,e.symm ▸ s⟩
  have z := reconstructTime E le_rfl
  exact ⟨fromClock E (e.symm ▸ l),z,ProjectedCensusFV2Cook.collapse.mp (decision z)⟩

end ProjectedCensusFV2ArbitraryCover

#print axioms ProjectedCensusFV2ArbitraryCover.Good
#print axioms ProjectedCensusFV2ArbitraryCover.sanitize
#print axioms ProjectedCensusFV2ArbitraryCover.sound
#print axioms ProjectedCensusFV2ArbitraryCover.time
#print axioms ProjectedCensusFV2ArbitraryCover.normalize
#print axioms ProjectedCensusFV2ArbitraryCover.decoder
