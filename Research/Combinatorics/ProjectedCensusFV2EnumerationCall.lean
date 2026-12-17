module
public import Research.Combinatorics.ProjectedCensusFV2ReplyTime
public import Research.Combinatorics.ProjectedCensusFV2PaddedEval

@[expose] public section
namespace ProjectedCensusFV2EnumerationCall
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
open ProjectedCensusFV2Envelope (parseList parseEntry reply_roundtrip clock clock_transfer exponent)
open ProjectedCensusFV2WireAPI (adapt readReply)
open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Envelope (interfaceSize)
open ProjectedCensusFV2Fallback (cnfSize)
open ProjectedCensusFV2Original (budget toCNF extent extent_spec verifier initial_bound)
open ProjectedCensusFV2WireAPI (linearSize)
open ProjectedCensusFV8D (CNF)
open ProjectedCensusFV2GateClauses (FormTime)
variable {q k a A : ℕ} {M : Table q k} {m d : α → ℕ} {cs : α → CNF}

def allowance (a A : ℕ) := exponent a (exponent a A (upper linearSize)) interfaceSize

def padding (a A : ℕ) := exponent a (allowance a A) (4*input+1)

def Ready (x : α → Word) (m : α → ℕ) (a A : ℕ) :=
  NatTime x m ∧ ∃ n, NatTime x n ∧ ∀ i, clock a (allowance a A) (m i) ≤ n i

theorem move (h : Ready x m a A) {β : Type} (r : β → α) {y : β → Word}
    (u : Poly y (fun i => x (r i))) : Ready y (fun i => m (r i)) a A := by
  obtain ⟨hm,n,hn,b⟩ := h
  exact ⟨thenRun u (reindex hm r),fun i => n (r i),thenRun u (reindex hn r),fun i => b (r i)⟩

theorem ready (a A : ℕ) (x : α → Word) :
    Ready (ProjectedCensusFV2PaddedEval.pad x a (padding a A)) (fun i => budget (x i)) a A := by
  let y := ProjectedCensusFV2PaddedEval.pad x a (padding a A)
  have c (j : ℕ) : NatTime y (fun _ => j) := constant _ _
  have u := thenRun (ProjectedCensusFV2PaddedEval.recover x a (padding a A))
    (ProjectedCensusFV2UnaryMath.length x)
  refine ⟨plus _ _ (ProjectedCensusFV2UnaryMath.mul _ _ (c 4) u) (c 1),
    fun i => (y i).length,ProjectedCensusFV2UnaryMath.length y,fun i => ?_⟩
  exact (clock_transfer a (allowance a A) (4*input+1) (x i).length (budget (x i)) le_rfl).trans
    (ProjectedCensusFV2PaddedEval.capacity _ _ _)

theorem bound (a A m : ℕ) (cs : CNF) (d : ℕ) (le : cnfSize cs d ≤ interfaceSize.val m) :
    clock a A (encode (verifier (extent cs d) cs (extent_spec cs d).2) d).length ≤
      clock a (allowance a A) m := by
  let s := verifier (extent cs d) cs (extent_spec cs d).2
  have e := initial_bound _ _ (extent_spec cs d).2
  have size : s.n+s.gs.length ≤ linearSize.val (cnfSize cs d) := by
    change s.n+s.gs.length ≤ cnfSize cs d+(4*cnfSize cs d+1)
    apply (Nat.add_le_add e.1 e.2).trans
    unfold budget cnfSize
    omega
  exact (clock_transfer a A _ _ _ (wire_bound linearSize s d _ size (extent_spec cs d).1)).trans
    (clock_transfer a _ interfaceSize m _ le)

theorem call (hM : Enumerates M a A) (h : Ready x m a A)
    (hd : NatTime x d) (hc : FormTime x cs) (le : ∀ i, cnfSize (cs i) (d i) ≤ interfaceSize.val (m i)) :
    Poly x (fun i => serialize (toCNF (adapt (algorithm M a A)) (cs i) (d i))) := by
  obtain ⟨_,n,hn,b⟩ := h
  let s := fun i => verifier (extent (cs i) (d i)) (cs i) (extent_spec (cs i) (d i)).2
  let y := fun i => encode (s i) (d i)
  have hy : Poly x y := ProjectedCensusFV2ProgramEncode.time
    (ProjectedCensusFV2ExtentTime.query hd hc) hd
  have u := thenRun (concat hn hy) (ProjectedCensusFV2Totalize.cutoff (x := y) M n)
  have e (i : α) : result M (n i) (y i) = algorithm M a A (y i) :=
    (stable M _ _ _ (hM.1 (s i) (d i) (extent_spec _ _).1)
      ((bound a A _ _ _ (le i)).trans (b i))).2
  simp only [e] at u
  exact ProjectedCensusFV2ReplyTime.time u

end ProjectedCensusFV2EnumerationCall

#print axioms ProjectedCensusFV2EnumerationCall.allowance
#print axioms ProjectedCensusFV2EnumerationCall.padding
#print axioms ProjectedCensusFV2EnumerationCall.Ready
#print axioms ProjectedCensusFV2EnumerationCall.move
#print axioms ProjectedCensusFV2EnumerationCall.ready
#print axioms ProjectedCensusFV2EnumerationCall.bound
#print axioms ProjectedCensusFV2EnumerationCall.call
