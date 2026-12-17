module
public import Research.Combinatorics.ProjectedCensusFV2CensusCall

@[expose] public section
namespace ProjectedCensusFV2FirstWitness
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
open ProjectedCensusFV2CensusCall (Stage oracle Fits)
open ProjectedCensusFV2ExpressionEval (accept)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV8G (acceptB replyWords smallCandidates smallScan)
open ProjectedCensusFV8E (firstAccepted)
open ProjectedCensusFV8 (readWire)
open ProjectedCensusFV8F (bitsAt bits_length)
open ProjectedCensusFV2EveryTime (inputs)
variable {w : α → Word} {l : α → List Word} {n j : α → ℕ}

def accepts (s : Verifier) := acceptB s.n s.o s.gs

def resultCode : Option Word → Word
  | none => []
  | some v => true :: v

theorem test (h : Poly x (fun i => program (s i))) (hw : Poly x w) :
    BitTime x (fun i => accepts (s i) (w i)) := by
  let z := fun i => decide ((w i).length = (s i).n)
  have u := ProjectedCensusFV2UnaryEq.equal _ _ (thenRun hw (ProjectedCensusFV2UnaryMath.length _))
    (fields h).1
  apply branch z u
  · exact accept (s := fun p : {i // z i = true} => s p.val) (reindex h Subtype.val) (reindex hw Subtype.val)
      (fun p => of_decide_eq_true p.property)
  · have e (p : {i // z i = false}) : accepts (s p.val) (w p.val) = false := by
      simp [accepts,acceptB,of_decide_eq_false p.property]
    simp only [e]
    exact constant _ _

theorem spec (s : Verifier) (l : List Word) :
    let y := (l.find? (accepts s)).getD (encodeNat s.n)
    resultCode (firstAccepted (accepts s) l) = if accepts s y then true::y else [] := by
  induction l with
  | nil => simp [accepts,firstAccepted,resultCode,acceptB,encodeNat]
  | cons w l ih =>
    cases h : accepts s w <;> simp [List.find?,firstAccepted,h,ih]
    rfl

theorem time (h : Poly x (fun i => program (s i))) (hl : Poly x (fun i => serialize (l i))) :
    Poly x (fun i => resultCode (firstAccepted (accepts (s i)) (l i))) := by
  let u := fun p : Σ _ : α, Word => x p.1
  let v := fun p : Σ _ : α, Word => p.2
  have t := ProjectedCensusFV2EveryTime.choose (x := x) (β := fun _ => Word) l (fun _ => id)
    (fun i => accepts (s i)) (fun i => encodeNat (s i).n) (by simpa using hl)
    (test (s := fun p : Σ _ : α, Word => s p.1) (thenRun (first u v) (reindex h Sigma.fst)) (second u v))
    (fields h).1
  simp only [spec]
  exact conditional (test h t) (concat (constant _ [true]) t) (constant _ [])

theorem brute (h : Poly x (fun i => program (s i))) (pow : NatTime x (fun i => 2^(s i).n)) :
    Poly x (fun i => resultCode (ProjectedCensusFV2C.bruteWitness (s i))) := by
  apply time h
  apply listRange _ _ pow
  exact ProjectedCensusFV2BinaryInteger.binary (params_spec x _).1 (lift (fields h).1)

end ProjectedCensusFV2FirstWitness

#print axioms ProjectedCensusFV2FirstWitness.accepts
#print axioms ProjectedCensusFV2FirstWitness.resultCode
#print axioms ProjectedCensusFV2FirstWitness.test
#print axioms ProjectedCensusFV2FirstWitness.spec
#print axioms ProjectedCensusFV2FirstWitness.time
#print axioms ProjectedCensusFV2FirstWitness.brute
