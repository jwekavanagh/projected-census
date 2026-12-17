module
public import Research.Combinatorics.ProjectedCensusFV2RawTime

@[expose] public section
namespace ProjectedCensusFV2MatrixTime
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
open Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2IterationData (iterate fields context)
open ProjectedCensusFV2UnaryMath (mul)
open ProjectedCensusFV2TupleQueries (listRange)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2EveryTime (inputs)
variable {n : α → ℕ} {M N : (i : α) → Mat (n i) (n i)}
variable {a b c : (i : α) → Fin (n i)}

def wire {n : ℕ} (M : Mat n n) :=
  serialize ((List.finRange n).map (fun j => List.ofFn (M j)))

abbrev MT (x : α → Word) {n : α → ℕ} (M : (i : α) → Mat (n i) (n i)) :=
  Poly x (fun i => wire (M i))

abbrev IT (x : α → Word) {n : α → ℕ} (a : (i : α) → Fin (n i)) :=
  NatTime x (fun i => (a i).val)

theorem enumeration {n : ℕ} (f : ℕ → Word) :
    (List.range n).map f = (List.finRange n).map (fun i => f i.val) := by
  apply List.ext_getElem <;> simp

theorem assemble (hn : NatTime x n)
    (h : Poly (params x n) (fun a => List.ofFn (M a.val.1 ⟨a.val.2,a.property⟩))) :
    MT x M := by
  let f := fun i j => if e : j < n i then List.ofFn (M i ⟨j,e⟩) else []
  have e (p : Index n) : f p.val.1 p.val.2 = List.ofFn (M p.val.1 ⟨p.val.2,p.property⟩) :=
    dite_eq_left p.property
  have u := listRange n f hn (by simp only [e]; exact h)
  simp only [enumeration,f,Fin.isLt,dite_true] at u
  exact u

theorem getRow (h : MT x M) (ha : IT x a) :
    Poly x (fun i => List.ofFn (M i (a i))) := by
  have u := ProjectedCensusFV2EncodedLoop.access (β := fun i => Fin (n i))
    (fun i => List.finRange (n i)) (fun i j => List.ofFn (M i j))
    (fun i => (a i).val) (fun i => by simp) h ha
  simpa using u

theorem cell (h : MT x M) (ha : IT x a) (hb : IT x b) :
    BitTime x (fun i => M i (a i) (b i)) := by
  simpa [extend] using ProjectedCensusFV2FourTime.coord (z := fun i => M i (a i))
    (j := fun i => (b i).val) (getRow h ha) hb

theorem unitTime (hn : NatTime x n) : MT x (fun i => identity (n i)) := by
  apply assemble hn
  exact ProjectedCensusFV2PackedRow.basis (n := fun a : Index n => n a.val.1)
    (b := fun a => ⟨a.val.2,a.property⟩) (lift hn) (params_spec x n).1

theorem length {n : ℕ} (M : Mat n n) : (wire M).length = n*(2*n+2)+1 := by
  have e (l : List (Fin n)) :
      (data (l.map (fun j => List.ofFn (M j)))).length = l.length*(2*n+2) := by
    induction l with
    | nil => simp [data]
    | cons j l ih =>
      unfold data at *
      simp only [List.map_cons,List.flatMap_cons,List.length_append,ih,List.length_cons,
        emit,entry_length,List.length_ofFn,Nat.succ_mul]
      omega
  simp [wire,ProjectedCensusFV2ListScan.codec,e]

end ProjectedCensusFV2MatrixTime

#print axioms ProjectedCensusFV2MatrixTime.wire
#print axioms ProjectedCensusFV2MatrixTime.enumeration
#print axioms ProjectedCensusFV2MatrixTime.assemble
#print axioms ProjectedCensusFV2MatrixTime.getRow
#print axioms ProjectedCensusFV2MatrixTime.cell
#print axioms ProjectedCensusFV2MatrixTime.unitTime
#print axioms ProjectedCensusFV2MatrixTime.length
