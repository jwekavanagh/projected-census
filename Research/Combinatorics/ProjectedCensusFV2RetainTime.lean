module
public import Research.Combinatorics.ProjectedCensusFV2ProjectedRecord

@[expose] public section
namespace ProjectedCensusFV2RetainTime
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
open ProjectedCensusFV8G (valueAt projectedSet projected_mem tuple_length decodeReply extractRecords recordsFor)
open ProjectedCensusFV8F (projectedValues msb_range)
open ProjectedCensusFV8E (recordOK recordOK_spec retainRecords)
open ProjectedCensusFV2SmallCensus (slice)
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2BinaryInteger (binary)
variable {p K : α → ℕ} {S : α → Finset ℕ}
open ProjectedCensusFV2IncidenceTime (mask cardinal)
open ProjectedCensusFV2ProjectedRecord (time)

theorem criterion (b c : ℕ) (l : List ℕ) (len : l.length = b) :
    recordOK b c l = decide ((l.toFinset ∩ Finset.range c).card = b) := by
  rw [Bool.eq_iff_iff,recordOK_spec,decide_eq_true_eq]
  constructor
  · rintro ⟨_,e,lt⟩
    have sub : l.toFinset ⊆ Finset.range c :=
      fun j hj => Finset.mem_range.mpr (lt j (List.mem_toFinset.mp hj))
    rw [Finset.inter_eq_left.mpr sub,e]
  · intro e
    have sub : l.toFinset ∩ Finset.range c ⊆ l.toFinset := Finset.inter_subset_left
    have u := Finset.eq_of_subset_of_card_le sub (by rw [e,← len]; exact l.toFinset_card_le)
    have t := Finset.inter_eq_left.mp u
    rw [u] at e
    exact ⟨len,e,fun j hj => Finset.mem_range.mp (t (List.mem_toFinset.mpr hj))⟩

def extract (b p c : ℕ) (w : Word) :=
  extractRecords b p c [w]

theorem singleton (hw : Poly x w) (hp : NatTime x p) (hb : NatTime x b)
    (hc : NatTime x c) (pow : NatTime x (fun i => 2^p i)) (le : ∀ i, c i ≤ 2^p i) :
    Poly x (fun i => serialize ((extract (b i) (p i) (c i) (w i)).map (mask (2^p i)))) := by
  have v := time hw hp hb pow
  have t := equal _ _ (cardinal v hc le) hb
  have u := equal _ _ (thenRun hw (ProjectedCensusFV2UnaryMath.length _)) (mul _ _ hb hp)
  have e (i : α) : serialize ((extract (b i) (p i) (c i) (w i)).map (mask (2^p i))) =
      if decide ((w i).length = b i*p i) &&
          decide (((projectedSet (w i) (b i) (p i)) ∩ Finset.range (c i)).card = b i)
      then [true] ++ (entry (mask (2^p i) (projectedSet (w i) (b i) (p i))) ++ [false])
      else [false] := by
    have l : (projectedValues (readWire (w i)) (b i) (p i)).length = b i := tuple_length _ _
    by_cases h : (w i).length = b i*p i
    · simp only [extract,extractRecords,decodeReply,h,ite_true,decide_true,Bool.true_and,
        List.filterMap_cons,List.filterMap_nil,retainRecords,List.filter_cons,
        criterion _ _ _ l,projectedSet,decide_eq_true_eq]
      split_ifs <;> first | rfl | simp_all only [decide_eq_true_eq,not_true_eq_false]
    · simp [extract,extractRecords,decodeReply,h,retainRecords,serialize]
  simp only [e]
  exact conditional (logic (· && ·) _ _ u t)
    (concat (constant _ [true]) (pair v (constant _ [false]))) (constant _ [false])

theorem flatten (b p c : ℕ) (l : List Word) :
    extractRecords b p c l = l.flatMap (extract b p c) := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    rw [List.flatMap_cons,← ih]
    unfold extract extractRecords retainRecords
    cases e : decodeReply b p w with
    | none => simp [e]
    | some v => cases h : recordOK b c v <;> simp [e,h]

theorem all (hl : Poly x (fun i => serialize (l i))) (hp : NatTime x p) (hb : NatTime x b)
    (hc : NatTime x c) (pow : NatTime x (fun i => 2^p i)) (le : ∀ i, c i ≤ 2^p i) :
    Poly x (fun i => serialize ((extractRecords (b i) (p i) (c i) (l i)).map (mask (2^p i)))) := by
  let u := fun q : Σ _ : α, Word => x q.1
  let v := fun q : Σ _ : α, Word => q.2
  have up {y : α → Word} (h : Poly x y) := thenRun (first u v) (reindex h Sigma.fst)
  simp only [flatten,List.map_flatMap]
  apply ProjectedCensusFV2EncodedLoop.expand (β := fun _ => Word) l (fun _ => id)
    (fun i t => (extract (b i) (p i) (c i) t).map (mask (2^p i)))
  · simpa using hl
  · exact singleton (second u v) (up hp) (up hb) (up hc) (up pow) (fun q => le q.1)

end ProjectedCensusFV2RetainTime

#print axioms ProjectedCensusFV2RetainTime.criterion
#print axioms ProjectedCensusFV2RetainTime.extract
#print axioms ProjectedCensusFV2RetainTime.singleton
#print axioms ProjectedCensusFV2RetainTime.flatten
#print axioms ProjectedCensusFV2RetainTime.all
