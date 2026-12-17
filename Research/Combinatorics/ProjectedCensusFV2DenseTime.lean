module
public import Research.Combinatorics.ProjectedCensusFV2PascalTime

@[expose] public section
namespace ProjectedCensusFV2DenseTime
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

def dense {D : Dim} (k b : ℕ) (A : Table (F D)) :=
  matrix (fun p : Cell (k+1) (b+1) => code (A p.1.val p.2.val))

def DT (x : α → Word) {D : α → Dim} (k b : α → ℕ) (A : (i : α) → Table (F (D i))) :=
  Poly x (fun i => dense (k i) (b i) (A i)) ∧
    ∀ i, ProjectedCensusFV2RootTable.pack (k i) (b i) (A i) = A i

theorem transport {β : Type} (r : β → α) {y : β → Word} (hy : Poly y (fun i => x (r i)))
    (ha : DT x k b A) : DT y (k ∘ r) (b ∘ r) (fun i => A (r i)) :=
  ⟨thenRun hy (reindex ha.1 r),fun i => ha.2 (r i)⟩

theorem read (h : Ready x D) (hk : NatTime x k) (hb : NatTime x b)
    (ha : DT x k b A) (hn : NatTime x n) (hm : NatTime x m) :
    FT x (fun i => A i (n i) (m i)) := by
  let p : (i : α) → Cell (k i+1) (b i+1) := fun i => (⟨n i-(n i-k i),by omega⟩,⟨m i-(m i-b i),by omega⟩)
  have hp : LTm x p := concat (diff hn (diff hn hk)) (diff hm (diff hm hb))
  have v : FT x (fun i => A i (p i).1.val (p i).2.val) :=
    access (fun i q => code (A i q.1.val q.2.val)) ha.1 hp
  refine agree (choose (leTime hn hk) (choose (leTime hm hb) v (zero h)) (zero h)) ?_
  intro i
  have e := congrFun (congrFun (ha.2 i) (n i)) (m i)
  simp only [p,decide_eq_true_eq]
  by_cases hn : n i ≤ k i <;> by_cases hm : m i ≤ b i <;>
    simpa [ProjectedCensusFV2RootTable.pack,hn,hm,Nat.sub_eq_zero_of_le] using congrArg ProjectedCensusFV2LongField.code e

theorem construct (hk : NatTime x k) (hb : NatTime x b)
    (f : ∀ {β : Type} (r : β → α) {y : β → Word} (n m : β → ℕ),
      Poly y (fun i => x (r i)) → NatTime y n → NatTime y m →
      FT y (fun i => A (r i) (n i) (m i))) :
    DT x k b (fun i => ProjectedCensusFV2RootTable.pack (k i) (b i) (A i)) := by
  constructor
  · unfold dense
    apply make (inc hk) (inc hb)
    intro β r y p hy hp
    refine agree (f r _ _ hy (coords hp).1 (coords hp).2) ?_
    intro i
    simp [ProjectedCensusFV2RootTable.pack,Nat.le_of_lt_succ (p i).1.isLt,
      Nat.le_of_lt_succ (p i).2.isLt]
  intro i
  funext n m
  simp +contextual [ProjectedCensusFV2RootTable.pack]

end ProjectedCensusFV2DenseTime

#print axioms ProjectedCensusFV2DenseTime.dense
#print axioms ProjectedCensusFV2DenseTime.DT
#print axioms ProjectedCensusFV2DenseTime.transport
#print axioms ProjectedCensusFV2DenseTime.read
#print axioms ProjectedCensusFV2DenseTime.construct
