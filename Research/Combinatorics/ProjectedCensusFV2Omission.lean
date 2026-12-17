module
public import Research.Combinatorics.ProjectedCensusFV2PrefixSlice

@[expose] public section
namespace ProjectedCensusFV2Omission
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
open ProjectedCensusFV2GroupCover (labels oracle)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2ListScan (strip pack)
variable {l : α → List Word} {L : (i : α) → List (Bits (t i))}

def tag (t i : ℕ) : Bits t := fun j => digit (i.testBit j.val)

theorem injective {t : ℕ} : Function.Injective (@index t) := by
  intro y z h
  have e := congrArg (BitVec.ofNat t) h
  have a (v : Bits t) (i : Fin t) :
      (BitVec.ofNat t (index v)).getLsbD i.val = bit (v i) := by
    let l := word v
    have len : l.length = t := List.length_ofFn
    have hi : i.val < l.length := len.symm ▸ i.isLt
    change (BitVec.ofNat t (BitVec.ofBoolListLE l).toNat).getLsbD i.val = _
    refine (congrArg (fun n => (BitVec.ofNat n (BitVec.ofBoolListLE l).toNat).getLsbD i.val) len.symm).trans ?_
    rw [BitVec.ofNat_toNat,BitVec.setWidth_eq,BitVec.getLsbD_ofBoolListLE,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi,Option.getD_some]
    simp [l,word]
  funext i
  apply (show ∀ x y : ZMod 2, bit x = bit y → x = y by decide)
  rw [← a,← a,e]

theorem eq {t : ℕ} (l : List (Bits t)) :
    omitted (2^t) (l.map index) =
      ((List.range (2^t)).find? (fun j => l.all fun v => decide (tag t j ≠ v))).getD 0 := by
  have aux (u : List ℕ) (hu : ∀ i ∈ u, i < 2^t) :
      u.find? (fun j => decide (j ∉ l.map index)) =
        u.find? (fun j => l.all fun v => decide (tag t j ≠ v)) := by
    induction u with
    | nil => rfl
    | cons j u ih =>
      have e : ProjectedCensusFV2Tuple.index (tag t j) = j := index_spec j (hu _ (by simp))
      have f : decide (j ∉ l.map index) = l.all (fun v => decide (tag t j ≠ v)) := by
        rw [Bool.eq_iff_iff,decide_eq_true_eq,List.all_eq_true]
        constructor
        · intro a v hv
          exact decide_eq_true (fun eq => a (List.mem_map.mpr ⟨v,hv,eq ▸ e⟩))
        · intro a h
          obtain ⟨v,hv,he⟩ := List.mem_map.mp h
          exact of_decide_eq_true (a v hv) (injective (e.trans he.symm))
      simp only [List.find?,f,ih (fun i hi => hu i (by simp [hi]))]
  exact congrArg (fun w => w.getD 0) (aux _ (fun _ => List.mem_range.mp))

theorem tagTime (ht : NatTime x t) (hj : NatTime x j) :
    FieldTime (b := t) x (fun i => tag (t i) (j i)) := by
  simp only [FieldTime,word,tag,show ∀ b : Bool, bit (digit b) = b by decide]
  apply tab _ _ ht
  exact ProjectedCensusFV2GroupTime.indexBit (lift hj) (params_spec x t).1

end ProjectedCensusFV2Omission

#print axioms ProjectedCensusFV2Omission.tag
#print axioms ProjectedCensusFV2Omission.injective
#print axioms ProjectedCensusFV2Omission.eq
#print axioms ProjectedCensusFV2Omission.tagTime
