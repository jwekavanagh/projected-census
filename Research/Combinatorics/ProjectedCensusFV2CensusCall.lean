module
public import Research.Combinatorics.ProjectedCensusFV2CensusCompiler

@[expose] public section
namespace ProjectedCensusFV2CensusCall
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
open ProjectedCensusFV2EnumerationCall (Ready call)
open ProjectedCensusFV2AffineWire (rows)
open ProjectedCensusFV2ShortenTime (program fields)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV8C (Row)
open ProjectedCensusFV8G (smallQuery largeQuery gCap bCap)
open ProjectedCensusFV2Fallback (small_size cutoff_size)
variable {s : α → Verifier} {rs : α → List Row} {b c : α → ℕ}

def Stage (x : α → Word) (m : α → ℕ) (a A : ℕ) (s : α → Verifier) :=
  Ready x m a A ∧ Poly x (fun i => program (s i)) ∧
  (∀ i, (s i).n ≤ m i) ∧ ∀ i, (s i).gs.length ≤ gCap (m i)

theorem move (h : Stage x m a A s) {β : Type} (r : β → α) {y : β → Word}
    (u : Poly y (fun i => x (r i))) : Stage y (fun i => m (r i)) a A (fun i => s (r i)) :=
  ⟨ProjectedCensusFV2EnumerationCall.move h.1 r u,thenRun u (reindex h.2.1 r),
    fun i => h.2.2.1 (r i),fun i => h.2.2.2 (r i)⟩

def oracle (M : Table q k) (a A : ℕ) := toCNF (adapt (algorithm M a A))

theorem small (hM : Enumerates M a A) (h : Stage x m a A s) (hb : NatTime x b)
    (le : ∀ i, b i ≤ bCap (m i)) :
    Poly x (fun i => serialize (oracle M a A (smallQuery (s i).n (s i).o (b i) (s i).gs)
      (b i * (s i).n))) :=
  call hM h.1 (mul _ _ hb (fields h.2.1).1) (ProjectedCensusFV2CensusCompiler.small hb h.2.1)
    (fun i => small_size _ _ _ (h.2.2.1 i) (h.2.2.2 i) (le i))

def Fits (s : Verifier) (m : ℕ) (rs : List Row) :=
  rs.length ≤ m ∧ (∀ r ∈ rs, ∀ j ∈ r.wires, j < s.n) ∧ ∀ r ∈ rs, r.wires.length ≤ s.n

theorem large (hM : Enumerates M a A) (h : Stage x m a A s) (hb : NatTime x b)
    (le : ∀ i, b i ≤ bCap (m i)) (hc : NatTime x c) (cut : ∀ i, c i ≤ 2^(rs i).length)
    (hr : Poly x (fun i => rows (rs i))) (pow : NatTime x (fun i => 2^(rs i).length))
    (fit : ∀ i, Fits (s i) (m i) (rs i)) :
    Poly x (fun i => serialize (oracle M a A (largeQuery (s i).n (s i).o (b i) (c i) (s i).gs (rs i))
      (b i * (rs i).length))) :=
  call hM h.1 (mul _ _ hb (ProjectedCensusFV2ProjectionGuard.count hr))
    (ProjectedCensusFV2CensusCompiler.large hb hc h.2.1 hr pow)
    (fun i => cutoff_size _ _ _ _ _ (h.2.2.1 i) (h.2.2.2 i) (le i)
      (fit i).1 (cut i) (fit i).2.1 (fit i).2.2)

end ProjectedCensusFV2CensusCall

#print axioms ProjectedCensusFV2CensusCall.Stage
#print axioms ProjectedCensusFV2CensusCall.move
#print axioms ProjectedCensusFV2CensusCall.oracle
#print axioms ProjectedCensusFV2CensusCall.small
#print axioms ProjectedCensusFV2CensusCall.Fits
#print axioms ProjectedCensusFV2CensusCall.large
