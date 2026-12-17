module
public import Research.Combinatorics.ProjectedCensusFV2JointQuery

@[expose] public section
namespace ProjectedCensusFV2JointSAT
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
open ProjectedCensusFV2JointQuery (Input predicate instanceBits test affine)
open ProjectedCensusFV2Masks (SAT)

structure Compiler where
  f : Word → Word
  time : Time 1 f
  correct : ∀ i : Input, SAT (f (ProjectedCensusFV2JointQuery.bits i)) ↔
    ∃ u : Word, u.length ≤ ((ProjectedCensusFV2JointQuery.bits i).length+2)^2 ∧ predicate i u = true
  C : ℕ
  d : ℕ
  size : ∀ x : Word, (f x).length ≤ C*(x.length+2)^d

theorem exists_compiler : Nonempty Compiler := by
  obtain ⟨f,t,h⟩ := ProjectedCensusFV2JointQuery.reduction
  obtain ⟨C,d,q,k,M,g⟩ := (polynomial f).mp t
  refine ⟨f,t,h,C,d,fun x => ?_⟩
  rw [← (g x).2]
  exact ProjectedCensusFV2Composition.length _ _ _

variable {t m : ℕ} {s : Batch t} {z : Bits t}

theorem truth (R : Compiler) (fit : ∀ i, Fits m i.val (s i)) (forced : Forced s z)
    (p a b : Bits t) (j : Fin t) :
    SAT (R.f (instanceBits m s p a b j)) ↔ bit (affine p a b z j) = true := by
  let i : Input := ⟨t,m,s,p,a,b,j⟩
  refine (R.correct i).trans ?_
  constructor
  · rintro ⟨u,_,hu⟩
    change test m s p a b j u = true at hu
    obtain ⟨h,e⟩ := Bool.and_eq_true_iff.mp hu
    rwa [unique forced u h] at e
  · intro h
    obtain ⟨u,len,e⟩ := ProjectedCensusFV2JointWitness.exists_joint forced fit
    refine ⟨u,?_,?_⟩
    · rw [len,pow_two]
      apply Nat.mul_le_mul <;>
        simp only [i,ProjectedCensusFV2JointQuery.bits,instanceBits,encodeNat,List.length_append,
          List.length_replicate,List.length_cons,List.length_nil] <;> omega
    · change test m s p a b j u = true
      exact Bool.and_eq_true_iff.mpr ⟨e,by rw [unique forced u e]; exact h⟩

def bound (R : Compiler) (m : ℕ) := R.C*(m*(2*m+2)+12*m+12)^R.d

theorem size (R : Compiler) (fit : ∀ i, Fits m i.val (s i)) (le : t ≤ m)
    (p a b : Bits t) (j : Fin t) :
    (R.f (instanceBits m s p a b j)).length ≤ bound R m := by
  have hs : (stream m s).length ≤ t*(2*m+2)+1 := by
    unfold stream
    apply le_trans (ProjectedCensusFV2TupleClock.length_le _ m ?_)
    · rw [List.length_ofFn]
    · intro w hw
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
      exact (packet_size (fit i)).1.le
  apply (R.size _).trans
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  have := Nat.mul_le_mul_right (2*m+2) le
  simp only [instanceBits,encodeNat,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,entry_length,ProjectedCensusFV2FieldWire.length]
  omega

end ProjectedCensusFV2JointSAT

#print axioms ProjectedCensusFV2JointSAT.Compiler
#print axioms ProjectedCensusFV2JointSAT.exists_compiler
#print axioms ProjectedCensusFV2JointSAT.truth
#print axioms ProjectedCensusFV2JointSAT.bound
#print axioms ProjectedCensusFV2JointSAT.size
