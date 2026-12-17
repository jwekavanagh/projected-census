module
public import Research.Combinatorics.ProjectedCensusFV2JointTime
public import Research.Combinatorics.ProjectedCensusFV2Cook

@[expose] public section
namespace ProjectedCensusFV2JointQuery
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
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
open ProjectedCensusFV2FieldWire

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2ForcedBits
variable {s : (i : α) → Batch (t i)}

def affine {t : ℕ} (z a b y : Bits t) : Bits t := ProjectedCensusFV2Shift.mul z a y + b

def instanceBits {t : ℕ} (m : ℕ) (s : Batch t) (z a b : Bits t) (j : Fin t) :=
  encodeNat t ++ (encodeNat m ++ (encodeNat j.val ++ (entry (word z) ++
    (entry (word a) ++ (entry (word b) ++ stream m s)))))

def test {t : ℕ} (m : ℕ) (s : Batch t) (z a b : Bits t) (j : Fin t) (u : Word) :=
  joint m s u && bit (affine z a b (labels t m u) j)

theorem testTime (m : α → ℕ) (s : (i : α) → Batch (t i)) (z a b : (i : α) → Bits (t i))
    (j : (i : α) → Fin (t i)) (u : α → Word) :
    BitTime (fun i => entry (instanceBits (m i) (s i) (z i) (a i) (b i) (j i)) ++ u i)
      (fun i => test (m i) (s i) (z i) (a i) (b i) (j i) (u i)) := by
  let q := fun i => instanceBits (m i) (s i) (z i) (a i) (b i) (j i)
  let r := fun i => stream (m i) (s i)
  let rb := fun i => entry (word (b i)) ++ r i
  let ra := fun i => entry (word (a i)) ++ rb i
  let rz := fun i => entry (word (z i)) ++ ra i
  let rj := fun i => encodeNat (j i).val ++ rz i
  let rm := fun i => encodeNat (m i) ++ rj i
  obtain ⟨ht,h⟩ := pieces t rm (first q u)
  obtain ⟨hm,h⟩ := pieces m rj h
  obtain ⟨hj,h⟩ := pieces (fun i => (j i).val) rz h
  have hz := thenRun h (first (fun i => word (z i)) ra)
  have g := thenRun h (second (fun i => word (z i)) ra)
  have ha := thenRun g (first (fun i => word (a i)) rb)
  have v := thenRun g (second (fun i => word (a i)) rb)
  have hb := thenRun v (first (fun i => word (b i)) r)
  have hs := thenRun v (second (fun i => word (b i)) r)
  have hw := second q u
  have hl := ProjectedCensusFV2JointTime.labelsTime ht hm hw
  have p := ProjectedCensusFV2FieldProduct.product (z := z) (v := a) hz ha hl
  have d := ProjectedCensusFV2FieldWire.add (w := b) p hb
  exact logic (· && ·) _ _ (ProjectedCensusFV2JointTime.all (s := s) hm ht hw hs)
    (coord (j := j) d hj)

structure Input where
  t : ℕ
  m : ℕ
  s : Batch t
  z : Bits t
  a : Bits t
  b : Bits t
  j : Fin t

def bits (i : Input) := instanceBits i.m i.s i.z i.a i.b i.j

def predicate (i : Input) := test i.m i.s i.z i.a i.b i.j

theorem reduction :
    ∃ f, Time 1 f ∧ ∀ i : Input, ProjectedCensusFV2Masks.SAT (f (bits i)) ↔
      ∃ u : Word, u.length ≤ ((bits i).length+2)^2 ∧ predicate i u = true := by
  obtain ⟨V,hV,e⟩ := ProjectedCensusFV2Totalize.extend
    (testTime (α := Input × Word) (t := fun i => i.1.t) (fun i => i.1.m) (fun i => i.1.s)
      (fun i => i.1.z) (fun i => i.1.a) (fun i => i.1.b) (fun i => i.1.j) Prod.snd)
  let L := fun x : Word => ∃ u : Word, u.length ≤ (x.length+2)^2 ∧ V (entry x ++ u) = [true]
  obtain ⟨f,t,h⟩ := ProjectedCensusFV2Cook.hardness L ⟨2,V,hV,fun _ => Iff.rfl⟩
  refine ⟨f,t,fun i => (h _).symm.trans ?_⟩
  apply exists_congr
  intro u
  have eu : V (entry (bits i) ++ u) = [predicate i u] := e (i,u)
  simp only [eu,List.cons.injEq,and_true]

end ProjectedCensusFV2JointQuery

#print axioms ProjectedCensusFV2JointQuery.affine
#print axioms ProjectedCensusFV2JointQuery.instanceBits
#print axioms ProjectedCensusFV2JointQuery.test
#print axioms ProjectedCensusFV2JointQuery.testTime
#print axioms ProjectedCensusFV2JointQuery.Input
#print axioms ProjectedCensusFV2JointQuery.bits
#print axioms ProjectedCensusFV2JointQuery.predicate
#print axioms ProjectedCensusFV2JointQuery.reduction
