module
public import Research.Combinatorics.ProjectedCensusFV2PacketTime

@[expose] public section
namespace ProjectedCensusFV2CoverReply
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

def read (t : ℕ) (w : Word) : Bits t := fun i => digit (w[i.val]?.getD false)

def call (f : Word → Word) (m : ℕ) {t : ℕ} (s : Batch t) :=
  (readReply (f (request m s))).map (read t)

theorem roundtrip {t : ℕ} (z : Bits t) : read t (word z) = z := by
  funext i
  simp [read,word,i.isLt,show ∀ a : ZMod 2, digit (bit a) = a by decide]

theorem spec {f : Word → Word} {m t : ℕ} (h : Valid f m t)
    (s : Batch t) (fit : ∀ i, Fits m i.val (s i)) :
    (call f m s).length ≤ ProjectedCensusFV2Appendix.cap t ∧
      ∀ z, Forced s z → z ∈ call f m s := by
  obtain ⟨l,e,b,p⟩ := h s fit
  have eq : call f m s = l := by
    simp only [call,e,readReply,reply_roundtrip _ _ (reply_count _),Option.getD_some,
      List.map_map,Function.comp_def,roundtrip]
    exact List.map_id _
  rw [eq]
  exact ⟨b,p⟩

theorem parse (ht : NatTime x t) (hu : Poly x u) :
    FieldTime (b := t) x (fun i => read (t i) (u i)) := by
  simp only [FieldTime,word,read,show ∀ b : Bool, bit (digit b) = b by decide]
  apply tab _ _ ht
  exact ProjectedCensusFV2BitTab.read (lift hu) (params_spec x t).1

theorem time {f : Word → Word} (hf : Time 1 f) (hm : NatTime x m) (ht : NatTime x t)
    (hs : ∀ b, Poly (params x t) (fun i =>
      program (S i.val.1 ⟨i.val.2,i.property⟩ b))) :
    Poly x (fun i => serialize ((call f (m i) (S i)).map word)) := by
  have h := ProjectedCensusFV2PacketTime.time (S := S) hm ht hs
  have v := ProjectedCensusFV2ReplyTime.time (thenRun h (applyTime _ hf))
  simp only [call,List.map_map,Function.comp_def]
  apply mapWords _ _ v
  exact parse (t := fun i : α × Word => t i.1) (environment ht) (element x)

end ProjectedCensusFV2CoverReply

#print axioms ProjectedCensusFV2CoverReply.read
#print axioms ProjectedCensusFV2CoverReply.call
#print axioms ProjectedCensusFV2CoverReply.roundtrip
#print axioms ProjectedCensusFV2CoverReply.spec
#print axioms ProjectedCensusFV2CoverReply.parse
#print axioms ProjectedCensusFV2CoverReply.time
