module
public import Research.Combinatorics.ProjectedCensusFV2AffineTime

@[expose] public section
namespace ProjectedCensusFV2ForwardTime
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
open ProjectedCensusFV2MatrixTime (MT IT wire assemble getRow cell unitTime enumeration)
open ProjectedCensusFV2Gauss (form response replaceRow insertRow complete)
open ProjectedCensusFV2FormTime (VT test action)
open ProjectedCensusFV2PivotScan (Pos env pos up found)
open ProjectedCensusFV2MatrixOps (same selectRow swapTime)
variable {u : (i : α) → Vec (n i)}
open ProjectedCensusFV2RawTime (widthTime)
open ProjectedCensusFV2Uniform (tables)
open ProjectedCensusFV2Inverse (matrices width count scale)
open ProjectedCensusFV2MatrixFamily (bank completed paired)
open ProjectedCensusFV2Gauss (headVec project)
variable {m j : α → ℕ}
open ProjectedCensusFV8C (Row zeroRow)
open ProjectedCensusFV8 (readWire)
open ProjectedCensusFV2Inverse (affine forward backward)
open ProjectedCensusFV2ConvolutionTime (diff)
variable {p : α → ℕ} {r : α → Row} {label : α → Word}
open ProjectedCensusFV2AffineWire (code rows nums)
open ProjectedCensusFV2MatrixTime (enumeration)

theorem collect (p : α → ℕ) (f : (i : α) → Fin (p i) → Row) (hp : NatTime x p)
    (h : Poly (params x p) (fun a => code (f a.val.1 ⟨a.val.2,a.property⟩))) :
    Poly x (fun i => rows (List.ofFn (f i))) := by
  let g := fun i j => if e : j < p i then code (f i ⟨j,e⟩) else []
  have e (a : Index p) : g a.val.1 a.val.2 = code (f a.val.1 ⟨a.val.2,a.property⟩) :=
    dite_eq_left a.property
  have u := listRange p g hp (by simp only [e]; exact h)
  simp only [enumeration,g,Fin.isLt,dite_true] at u
  simp only [rows,List.ofFn_eq_map,List.map_map,Function.comp_def]
  exact u

theorem time (hn : NatTime x n) (hp : NatTime x p) (le : ∀ i, p i ≤ n i) (h : MT x M) :
    Poly x (fun i => rows (forward (M i) (p i))) := by
  unfold forward
  apply collect _ _ hp
  have lt (a : Index p) : a.val.2 < n a.val.1 := lt_of_lt_of_le a.property (le a.val.1)
  simp only [lt,dite_true]
  have v := getRow (n := fun a : Index p => n a.val.1) (M := fun a => M a.val.1)
    (a := fun a => ⟨a.val.2,lt a⟩) (lift h) (params_spec x p).1
  exact ProjectedCensusFV2AffineTime.time (lift hn) (p := fun _ => 0) (label := fun _ => [])
    (constant _ _) (constant _ _) v

theorem reverseTime (hn : NatTime x n) (hp : NatTime x p) (pos : ∀ i, p i ≠ 0)
    (h : MT x M) {k : α → ℕ}
    (hw : Poly x (fun i => ProjectedCensusFV8G.word (p i) (k i))) :
    Poly x (fun i => rows (backward (M i) (p i) (k i))) := by
  simp only [backward,pos,ite_false]
  apply collect _ _ hn
  have v := getRow (n := fun a : Index n => n a.val.1)
    (M := fun a => inverseMatrix (gaussPlan (M a.val.1)))
    (a := fun a => ⟨a.val.2,a.property⟩)
    (lift (ProjectedCensusFV2GaussTime.inverse hn h)) (params_spec x n).1
  exact ProjectedCensusFV2AffineTime.time (lift hn) (lift hp) (lift hw) v

end ProjectedCensusFV2ForwardTime

#print axioms ProjectedCensusFV2ForwardTime.collect
#print axioms ProjectedCensusFV2ForwardTime.time
#print axioms ProjectedCensusFV2ForwardTime.reverseTime
