module
public import Research.Combinatorics.ProjectedCensusFV2Omission
public import Research.Combinatorics.ProjectedCensusFV2StepCases

@[expose] public section
namespace ProjectedCensusFV2VictimTime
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
open ProjectedCensusFV2PrefixSlice (takeList takeWord erase)
open ProjectedCensusFV2Omission (tag tagTime)
open ProjectedCensusFV2IterationData (inputAt iterate context)
open ProjectedCensusFV2StepCases (splitTime)

theorem absent (ht : NatTime x t) (hj : NatTime x j)
    (h : Poly x (fun i => serialize ((L i).map word))) :
    BitTime x (fun i => (L i).all fun v => decide (tag (t i) (j i) ≠ v)) := by
  apply ProjectedCensusFV2EveryTime.all L (fun _ => word) _ h
  exact ProjectedCensusFV2PruneTime.unequal
    (v := fun q : Σ i, Bits (t i) => tag (t q.1) (j q.1)) (w := fun q => q.2)
    (ProjectedCensusFV2ModulusTime.outer t (tagTime ht hj))
    (ProjectedCensusFV2ModulusTime.inner x t)

theorem firstMissing (ht : NatTime x t) (pow : NatTime x (fun i => 2^t i))
    (h : Poly x (fun i => serialize ((L i).map word))) :
    NatTime x (fun i => omitted (2^t i) ((L i).map index)) := by
  simp only [NatTime,ProjectedCensusFV2Omission.eq]
  apply ProjectedCensusFV2EveryTime.choose (β := fun _ => ℕ)
    (fun i => List.range (2^t i)) (fun _ => encodeNat) _ (fun _ => 0)
    (listRange _ (fun _ => encodeNat) pow (params_spec x _).1) _ (constant _ _)
  let a := fun q : Σ _ : α, ℕ => x q.1
  let b := fun q : Σ _ : α, ℕ => encodeNat q.2
  have u := first a b
  exact absent (L := fun q => L q.1) (thenRun u (reindex ht Sigma.fst)) (second a b)
    (thenRun u (reindex h Sigma.fst))

theorem time (hf : Time 1 f) (N c : ℕ) (hs : Poly x (fun i => program (s i)))
    (ht : NatTime x t) (pow : NatTime x (fun i => 2^t i)) (hg : Poly x (fun i => serialize (G i))) :
    NatTime x (fun i => victim (t i) (oracle f N c (s i) (t i)) (G i)) := by
  let l := fun i => labels f N c (s i) (t i) ((G i).take (2^t i))
  have u := ProjectedCensusFV2GroupCover.time hf N c hs ht (takeList hg pow)
  have v := takeList u (diff pow (n := fun _ => 1) (constant _ _))
  simp only [← List.map_take] at v
  simp only [victim,oracle,← List.map_take]
  exact firstMissing (L := fun i => (l i).take (2^t i-1)) ht pow v

end ProjectedCensusFV2VictimTime

#print axioms ProjectedCensusFV2VictimTime.absent
#print axioms ProjectedCensusFV2VictimTime.firstMissing
#print axioms ProjectedCensusFV2VictimTime.time
