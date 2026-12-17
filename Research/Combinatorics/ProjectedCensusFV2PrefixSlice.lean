module
public import Research.Combinatorics.ProjectedCensusFV2GroupCover

@[expose] public section
namespace ProjectedCensusFV2PrefixSlice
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

theorem minTime (hn : NatTime x n) (hd : NatTime x d) :
    NatTime x (fun i => min (n i) (d i)) := by
  have e (i : α) : min (n i) (d i) = n i - (n i - d i) := by omega
  simp only [e]
  exact diff hn (diff hn hd)

theorem takeList (hl : Poly x (fun i => serialize (l i))) (hn : NatTime x n) :
    Poly x (fun i => serialize ((l i).take (n i))) := by
  let k := fun i => min (n i) (l i).length
  let g := fun i (j : ℕ) => (l i)[j]?.getD []
  have e (i : α) : (l i).take (n i) = (List.range (k i)).map (g i) := by
    apply List.ext_getElem
    · simp [k]
    intro j hj _
    have hj' : j < (l i).length := by simp only [List.length_take] at hj; omega
    simp [g,hj']
  simp only [e]
  apply listRange k g (minTime hn (ProjectedCensusFV2ListScan.length _ hl))
  have le (a : Index k) : a.val.2 < (l a.val.1).length :=
    a.property.trans_le (min_le_right _ _)
  simp only [g,fun a : Index k => List.getElem?_eq_getElem (le a),Option.getD_some]
  exact thenRun (concat (params_spec x k).1 (lift hl))
    (ProjectedCensusFV2ListAccess.get _ _ le)

theorem takeWord (hu : Poly x u) (hn : NatTime x n) :
    Poly x (fun i => (u i).take (n i)) := by
  let k := fun i => min (n i) (u i).length
  have e (i : α) : (u i).take (n i) =
      List.ofFn (fun j : Fin (k i) => (u i)[j.val]?.getD false) := by
    apply List.ext_getElem
    · simp [k]
    intro j hj _
    have hj' : j < (u i).length := by simp only [List.length_take] at hj; omega
    simp [hj']
  simp only [e]
  apply tab k _ (minTime hn (thenRun hu (ProjectedCensusFV2UnaryMath.length _)))
  exact read (lift hu) (params_spec x k).1

theorem erase (hl : Poly x (fun i => serialize (l i))) (hn : NatTime x n)
    (lt : ∀ i, n i < (l i).length) :
    Poly x (fun i => serialize ((l i).eraseIdx (n i))) := by
  have h := thenRun (concat (plus _ (fun _ => 1) hn (constant _ _)) hl)
    (ProjectedCensusFV2ListAccess.suffix l (fun i => n i+1) lt)
  have a := concat (strip _ (takeList hl hn)) (strip _ h)
  apply pack
  simpa only [List.eraseIdx_eq_take_drop_succ,data,List.flatMap_append] using a

end ProjectedCensusFV2PrefixSlice

#print axioms ProjectedCensusFV2PrefixSlice.minTime
#print axioms ProjectedCensusFV2PrefixSlice.takeList
#print axioms ProjectedCensusFV2PrefixSlice.takeWord
#print axioms ProjectedCensusFV2PrefixSlice.erase
