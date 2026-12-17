module
public import Research.Combinatorics.ProjectedCensusFV2GroupTime

@[expose] public section
namespace ProjectedCensusFV2GroupCover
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
open ProjectedCensusFV8 (wellFormed_append run run_append run_length readWire)
open ProjectedCensusFV8C (Expr eval bounded compile size andE orE compile_length compile_eval
  compile_valid eval_congr eval_and run_preserves size_pos bounded_mono)
open ProjectedCensusFV2ForcedBits (Batch Side Fits packet stream Forced)
open ProjectedCensusFV2Short (Group Live)
open ProjectedCensusFV2Predicate (select select_spec matchExpr)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV2ExpressionTime (ET combine variableTime literal)
open ProjectedCensusFV2ConvolutionTime (diff)
variable {s : α → Verifier} {e : α → Expr} {G : α → Group} {n d : α → ℕ}
open ProjectedCensusFV2Envelope (bits factor log_transfer)
open ProjectedCensusFV2SideCircuit (extend guardExpr)
open ProjectedCensusFV2SideRoom (base common room)
open ProjectedCensusFV2ForcedMachine (request Valid)
open ProjectedCensusFV2WireAPI (readReply)
open ProjectedCensusFV2Envelope (reply_roundtrip)
variable {S : (i : α) → Batch (t i)}
open ProjectedCensusFV2FoldCompiler (tree fold)
open ProjectedCensusFV2WidthScan (remn)
open ProjectedCensusFV2Short (Cover Correct omitted victim trim prefixes grow)
open ProjectedCensusFV2BooleanChain (choose)
open ProjectedCensusFV2PacketTime (commonTime)
variable {f : Word → Word}
open ProjectedCensusFV2GroupExpr (term group)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2BinaryInteger (binary)

open ProjectedCensusFV2Tuple (index index_spec)

def batch (s : Verifier) (t : ℕ) (G : Group) : Batch t :=
  fun j b => extend s (group s.n G j.val b) (ProjectedCensusFV2GroupExpr.spec _ _ _ _).1

def labels (f : Word → Word) (N c : ℕ) (s : Verifier) (t : ℕ) (G : Group) :=
  ProjectedCensusFV2CoverReply.call f (common N c s) (batch s t G)

def oracle (f : Word → Word) (N c : ℕ) (s : Verifier) (t : ℕ) : Cover :=
  fun G => (labels f N c s t G).map index

theorem truth (s : Verifier) (t : ℕ) (G : Group) (j : Fin t) (b : Bool) :
    let v := batch s t G j b
    (∃ w, Accept v.n v.o v.gs w) ↔
      ProjectedCensusFV2Short.Side s.n (acceptB s.n s.o s.gs) G j.val b := by
  have a := ProjectedCensusFV2GroupExpr.spec s.n G j.val b
  simp only [batch,ProjectedCensusFV2SideCircuit.spec]
  constructor
  · rintro ⟨w,h,e⟩
    obtain ⟨i,hi,v,g⟩ := (a.2.2 w h.1).mp e
    exact ⟨i,hi,⟨w,h.1,(acceptB_spec _ _ _ _).mpr h,g⟩,v⟩
  · rintro ⟨i,hi,⟨w,l,hw,g⟩,v⟩
    exact ⟨w,(acceptB_spec _ _ _ _).mp hw,(a.2.2 w l).mpr ⟨i,hi,v,g⟩⟩

theorem correct {s : Verifier} {N c t : ℕ} (ht : 0 < t)
    (upper : t ≤ ProjectedCensusFV2Short.bound (common N c s) c)
    (small : (2^t)^2 < common N c s) (ok : Valid f (common N c s) t) :
    Correct s.n t (acceptB s.n s.o s.gs) (oracle f N c s t) := by
  intro G len i hi h
  have le : G.length ≤ (base N c s)^10 := by
    rw [len]
    by_contra! bad
    have big := Nat.pow_le_pow_left bad.le 2
    rw [← pow_mul] at big
    exact (not_lt.mpr big) small
  have fit (j : Fin t) : Fits (common N c s) j.val (batch s t G j) := by
    apply room N c s upper j (fun b => group s.n G j.val b)
    intro b
    exact (ProjectedCensusFV2GroupExpr.spec _ _ _ _).2.1.trans
      (Nat.add_le_add (Nat.mul_le_mul_right _ le) (by decide))
  obtain ⟨count,mem⟩ := ProjectedCensusFV2CoverReply.spec ok _ fit
  let z : Bits t := fun j => digit (i.testBit j.val)
  have forced : Forced (batch s t G) z := by
    intro j b
    apply (truth s t G j b).trans
    rw [h _ j.isLt]
    simp only [z,show ∀ u : Bool, bit (digit u) = u by decide]
  rw [len] at hi
  refine ⟨?_,List.mem_map.mpr ⟨z,mem z forced,index_spec i hi⟩⟩
  rw [oracle,List.length_map]
  exact count.trans_lt ((Nat.sqrt_le_self _).trans_lt
    (Nat.sqrt_lt_self (one_lt_pow₀ (by decide) (by omega))))

theorem time (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (ht : NatTime x t) (hg : Poly x (fun i => serialize (G i))) :
    Poly x (fun i => serialize ((labels f N c (s i) (t i) (G i)).map word)) := by
  apply ProjectedCensusFV2CoverReply.time (S := fun i => batch (s i) (t i) (G i))
    hf (commonTime N c hs) ht
  intro b
  exact ProjectedCensusFV2SideCircuit.time (s := fun i : Index t => s i.val.1) (lift hs)
    (ProjectedCensusFV2GroupTime.time (n := fun i : Index t => (s i.val.1).n) (lift (fields hs).1) (G := fun i : Index t => G i.val.1)
      (lift hg) (params_spec x t).1 b) _

end ProjectedCensusFV2GroupCover

#print axioms ProjectedCensusFV2GroupCover.batch
#print axioms ProjectedCensusFV2GroupCover.labels
#print axioms ProjectedCensusFV2GroupCover.oracle
#print axioms ProjectedCensusFV2GroupCover.truth
#print axioms ProjectedCensusFV2GroupCover.correct
#print axioms ProjectedCensusFV2GroupCover.time
