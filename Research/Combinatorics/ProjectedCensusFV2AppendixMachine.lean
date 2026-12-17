module
public import Research.Combinatorics.ProjectedCensusFV2ThresholdEnumeration
public import Research.Combinatorics.ProjectedCensusFV2SweepTime

@[expose] public section
namespace ProjectedCensusFV2AppendixMachine
open ProjectedCensusFV2Triple hiding index
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer hiding Table
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly hiding carry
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire (word FieldTime)

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2Appendix (field cap)
open ProjectedCensusFV2ModulusTime (selectTime)
open ProjectedCensusFV2IterationData (iterate fields context inputAt)
open ProjectedCensusFV2ForcedTupleTime (list)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2StepCases (splitTime)
variable {n k d : α → ℕ}
open ProjectedCensusFV2LongField (Dim F raw code FT Ready move zero one add sub times pow)
variable {D : α → Dim} {a c : (i : α) → F (D i)}
open ProjectedCensusFV2LongOperations (same choose divide sum elements)
open ProjectedCensusFV2MatrixTime (IT)

open ProjectedCensusFV2WordArray (array build space arraySize spaceTime constTime inc carry)
open ProjectedCensusFV2GridTime (Cell Grid LTm coords loc matrix make access)
open ProjectedCensusFV2RootTable (Table Models translate columns orderX child reduce)
open ProjectedCensusFV2EquationStep (agree)
variable {A : (i : α) → Table (F (D i))}
open ProjectedCensusFV2DenseTime (DT dense transport read construct)
open ProjectedCensusFV2RootSearch (test leaf)
open ProjectedCensusFV2SolveTime (point points)
open ProjectedCensusFV2Long (table table_spec pairs recover long_room)
open ProjectedCensusFV2Interpolation (outer outer_ne powers interpolate long_interpolation)
open ProjectedCensusFV2RowTime (VT)
open ProjectedCensusFV2LongField (card)
variable {P : (i : α) → List (F (D i) × F (D i))}
open ProjectedCensusFV2PointCover (replies)
open ProjectedCensusFV2SideRoom (base common)
open ProjectedCensusFV2ShortenTime (program)
open ProjectedCensusFV2RecoverTime (capTime)
variable {s : α → Verifier} {f : Word → Word}
open ProjectedCensusFV2FieldPairs (allPoints)
open ProjectedCensusFV2Short (trial sweep bound alphabet_bound)
open ProjectedCensusFV2GroupCover (oracle)
open ProjectedCensusFV2Appendix (long enumerate limit)
open ProjectedCensusFV2PacketTime (commonTime)

open ProjectedCensusFV2ForcedMachine (Valid)
open ProjectedCensusFV2SweepTime (algorithm)
open ProjectedCensusFV2ThresholdEnumeration (Lists)
open ProjectedCensusFV2WireAPI (Singleton readReply)
open ProjectedCensusFV2Envelope (reply_roundtrip)

def Promise (f : Word → Word) (N c : ℕ) :=
  ∀ m ≥ N, ∃ t, 0 < t ∧ t ≤ bound m c ∧ Valid f m t

theorem correct {N c : ℕ} (ok : Promise f N c) :
    ProjectedCensusFV2Original.Covers (algorithm f N c) := by
  refine (ProjectedCensusFV2Appendix.reconstruction (common N c) c (oracle f N c)
    (replies f N c) (ProjectedCensusFV2LongTrial.padding N c) ?_).1
  intro s
  have ge : N ≤ common N c s := by
    unfold common
    exact le_trans (by unfold base; omega : N ≤ base N c s)
      (Nat.le_self_pow (by decide) _)
  obtain ⟨t,ht,u,v⟩ := ok _ ge
  exact ⟨t,ht,u,fun small => ProjectedCensusFV2GroupCover.correct ht u small v,
    fun _ => ProjectedCensusFV2PointCover.correct ht u v⟩

def answer (f : Word → Word) (N c : ℕ) (s : Verifier) (d : ℕ) :=
  if d = 0 then [[]] else algorithm f N c s d

theorem external (hf : Time 1 f) (N c : ℕ) (s : α → Verifier) (d : α → ℕ)
    (le : ∀ i, d i ≤ (s i).n) :
    Poly (fun i => encode (s i) (d i)) (fun i => serialize (answer f N c (s i) (d i))) := by
  let x := fun i => encode (s i) (d i)
  obtain ⟨n,t,g,_⟩ := ProjectedCensusFV2CircuitHeader.header s d (ident x)
  have hs : Poly x (fun i => program (s i)) :=
    concat n (concat (ProjectedCensusFV2CircuitHeader.addresses s d).1
      (concat g (ProjectedCensusFV2TapePrep.convertAll s d)))
  have y := ProjectedCensusFV2SweepTime.time hf N c hs t le
  refine agree (conditional (equal _ _ t (constTime _ 0)) (constant _ (serialize [[]])) y) ?_
  intro i
  simp only [answer,decide_eq_true_eq]
  split <;> rfl

theorem machine {N c : ℕ} (hf : Time 1 f) (ok : Promise f N c) :
    ∃ g, Time 1 g ∧ Lists g ∧ Singleton g := by
  let I := {p : Verifier × ℕ // p.2 ≤ p.1.n}
  obtain ⟨g,t,e⟩ := ProjectedCensusFV2Totalize.extend (external hf N c
    (fun i : I => i.val.1) (fun i => i.val.2) (fun i => i.property))
  refine ⟨g,t,?_,?_⟩
  · intro s d hd
    refine ⟨answer f N c s d,e ⟨(s,d),hd⟩,?_,by intro h; simp [answer,h]⟩
    unfold answer
    split
    next eq => simp [eq]
    exact (ProjectedCensusFV2Short.sweep_size _ _ _ _ _ _ _ _).2
  intro s d hd z hz hu
  have a := correct ok s d hd z hz hu
  have b : z ∈ answer f N c s d := by
    unfold answer
    split
    next eq =>
      obtain ⟨w,_,rfl⟩ := hz
      simp [eq]
    exact a
  have eq : g (encode s d) = serialize (answer f N c s d) := e ⟨(s,d),hd⟩
  rw [eq,readReply,reply_roundtrip _ _ (reply_count _)]
  exact b

end ProjectedCensusFV2AppendixMachine

#print axioms ProjectedCensusFV2AppendixMachine.Promise
#print axioms ProjectedCensusFV2AppendixMachine.correct
#print axioms ProjectedCensusFV2AppendixMachine.answer
#print axioms ProjectedCensusFV2AppendixMachine.external
#print axioms ProjectedCensusFV2AppendixMachine.machine
