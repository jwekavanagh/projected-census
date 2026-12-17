module
public import Research.Combinatorics.ProjectedCensusFV2PivotalTime
public import Research.Combinatorics.ProjectedCensusFV2SideCNF

@[expose] public section
namespace ProjectedCensusFV2PointCircuit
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
open ProjectedCensusFV2Appendix (field horner Replies ForcedReplies SideAt cap)

open ProjectedCensusFV2Masks (mask mask_bound parity_sum)

open ProjectedCensusFV2MaskTime (coeff maskTime)
open ProjectedCensusFV8C (Row rowExpr rowValue row_size row_eval parity_bounded)
open ProjectedCensusFV2PacketTime (commonTime)
variable {f : Word → Word} {a : (i : α) → Bits (t i)}

def row {t : ℕ} (d : ℕ) (x : Bits t) (j : Fin t) (b : Bool) : Row :=
  ⟨!b,mask (coeff (ProjectedCensusFV2Search.select t) x (ProjectedCensusFV2Shift.unit t) j.val) d⟩

theorem value {t : ℕ} (ht : 0 < t) (d : ℕ) (x : (field t ht).F)
    (j : Fin t) (b : Bool) (w : Word) :
    let D := field t ht
    let _ := D.field
    eval (readWire w) (rowExpr (row d x j b)) = true ↔
      bit (D.coords (horner x (w.take d)) j) = b := by
  let D := field t ht
  let _ := D.field
  let y := fun v : D.F => bit (D.coords v j)
  let z := ProjectedCensusFV2Search.select t
  have power (n : ℕ) : x^n = (ProjectedCensusFV2Shift.mul z x)^[n] (ProjectedCensusFV2Shift.unit t) := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih => rw [pow_succ',ih,Function.iterate_succ_apply']; rfl
  have e : coeff z x (ProjectedCensusFV2Shift.unit t) j.val = fun n => y (x^n) := by
    funext n
    unfold coeff ProjectedCensusFV2Exact.readBit
    rw [dite_eq_left j.isLt]
    have h : y (1*x^n) = y (x^n) := by rw [one_mul]
    rw [power] at h
    rw [power]
    exact h
  have h := parity_sum y (by simp [y,bit]) (by intro u v; simp [y,bit_sum]) x w d
  rw [← ProjectedCensusFV2SideCNF.horner_sum] at h
  dsimp only
  simp only [row_eval,rowValue,row]
  simp only [z] at e
  rw [e,h]
  exact (show ∀ a b : Bool, (((!b) != a) = true ↔ a = b) by decide) _ _

theorem legal {t n d : ℕ} (le : d ≤ n) (x : Bits t) (j : Fin t) (b : Bool) :
    bounded n (rowExpr (row d x j b)) :=
  ⟨trivial,parity_bounded _ _ (fun i hi => ((mask_bound _ _).2 i hi).trans_le le)⟩

theorem time (ht : NatTime x t) (pow : NatTime x (fun i => 2^t i))
    (hd : NatTime x d) (ha : FieldTime x a) (j : (i : α) → Fin (t i))
    (hj : NatTime x (fun i => (j i).val)) (b : Bool) :
    ET x (fun i => rowExpr (row (d i) (a i) (j i) b)) := by
  apply ProjectedCensusFV2ExpressionTime.affine
  exact concat (constant _ [!b]) (maskTime (ProjectedCensusFV2ModulusTime.selectTime ht pow)
    ha (ProjectedCensusFV2FieldProduct.oneTime ht) hj hd)

end ProjectedCensusFV2PointCircuit

#print axioms ProjectedCensusFV2PointCircuit.row
#print axioms ProjectedCensusFV2PointCircuit.value
#print axioms ProjectedCensusFV2PointCircuit.legal
#print axioms ProjectedCensusFV2PointCircuit.time
