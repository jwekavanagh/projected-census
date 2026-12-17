module
public import Research.Combinatorics.ProjectedCensusFV2PointCircuit

@[expose] public section
namespace ProjectedCensusFV2PointCover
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
open ProjectedCensusFV2RangeLoop (Index params generate)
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
open ProjectedCensusFV2Appendix (field horner Replies ForcedReplies SideAt cap)

open ProjectedCensusFV2Masks (mask mask_bound parity_sum)
open ProjectedCensusFV2Shift (unit)
open ProjectedCensusFV2MaskTime (coeff maskTime)
open ProjectedCensusFV8C (Row rowExpr rowValue row_size row_eval parity_bounded)
open ProjectedCensusFV2PacketTime (commonTime)
variable {f : Word → Word} {a : (i : α) → Bits (t i)}
open ProjectedCensusFV2PointCircuit (row legal value)
open ProjectedCensusFV2CoverReply (call)

def batch (s : Verifier) (d : ℕ) {t : ℕ} (x : Bits t) : Batch t :=
  fun i b => extend s (rowExpr (row (min d s.n) x i b)) (legal (min_le_right _ _) x i b)

def replies (f : Word → Word) (N c : ℕ) (s : Verifier) (d : ℕ) : Replies :=
  fun _ _ x => call f (common N c s) (batch s d x)

theorem truth (s : Verifier) (d : ℕ) (hd : d ≤ s.n) (t : ℕ) (ht : 0 < t)
    (x : (field t ht).F) (i : Fin t) (b : Bool) :
    let v := batch s d x i b
    (∃ w, Accept v.n v.o v.gs w) ↔ SideAt s d t ht x i b := by
  simp only [batch,ProjectedCensusFV2SideCircuit.spec,min_eq_left hd,SideAt]
  apply exists_congr
  intro w
  exact and_congr_right fun _ => value ht d x i b w

theorem fit (s : Verifier) (d : ℕ) (N c t : ℕ)
    (upper : t ≤ ProjectedCensusFV2Short.bound (common N c s) c) (x : Bits t) (i : Fin t) :
    Fits (common N c s) i.val (batch s d x i) := by
  apply room N c s upper i (fun b => rowExpr (row (min d s.n) x i b))
  intro b
  rw [row_size]
  apply Nat.add_le_add_right
  have h : (row (min d s.n) x i b).wires.length ≤ s.n :=
    (mask_bound _ _).1.trans (min_le_right _ _)
  have b0 : 1 ≤ base N c s := by unfold base; omega
  exact le_trans (by omega : 2*(row (min d s.n) x i b).wires.length ≤ 4*s.n+2)
    (Nat.le_mul_of_pos_left _ (Nat.pow_pos b0))

theorem correct {s : Verifier} {N c t : ℕ} (ht : 0 < t)
    (upper : t ≤ ProjectedCensusFV2Short.bound (common N c s) c)
    (ok : Valid f (common N c s) t) (d : ℕ) (hd : d ≤ s.n) :
    ForcedReplies s d t ht (replies f N c s d) := by
  intro x y h
  have u := ProjectedCensusFV2CoverReply.spec ok _ (fit s d N c t upper x)
  refine ⟨u.1,u.2 y ?_⟩
  intro i b
  exact (truth s d hd t ht x i b).trans (h i b)

theorem time (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (ht : NatTime x t) (pow : NatTime x (fun i => 2^t i)) (hd : NatTime x d)
    (ha : FieldTime x a) :
    Poly x (fun i => serialize ((call f (common N c (s i)) (batch (s i) (d i) (a i))).map word)) := by
  apply ProjectedCensusFV2CoverReply.time (S := fun i => batch (s i) (d i) (a i))
    hf (commonTime N c hs) ht
  intro b
  have u := ProjectedCensusFV2PrefixSlice.minTime hd (fields hs).1
  exact ProjectedCensusFV2SideCircuit.time (s := fun i : Index t => s i.val.1) (lift hs)
    (ProjectedCensusFV2PointCircuit.time (t := fun i : Index t => t i.val.1)
      (a := fun i => a i.val.1) (lift ht) (lift pow) (lift u) (lift ha)
      (fun i => ⟨i.val.2,i.property⟩) (params_spec x t).1 b) _

end ProjectedCensusFV2PointCover

#print axioms ProjectedCensusFV2PointCover.batch
#print axioms ProjectedCensusFV2PointCover.replies
#print axioms ProjectedCensusFV2PointCover.truth
#print axioms ProjectedCensusFV2PointCover.fit
#print axioms ProjectedCensusFV2PointCover.correct
#print axioms ProjectedCensusFV2PointCover.time
