module
public import Research.Combinatorics.ProjectedCensusFV2AffineWire

@[expose] public section
namespace ProjectedCensusFV2AffineTime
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
open ProjectedCensusFV2AffineWire (code rows nums fieldsTime consTime bound)
open ProjectedCensusFV2FourTime (coord)

def update (p j : ℕ) (w : Word) (bit : Bool) (r : Row) : Row :=
  if bit then
    if j < p then ⟨r.constant != readWire w j,r.wires⟩
    else ⟨r.constant,(if p = 0 then j else j-1)::r.wires⟩
  else r

theorem stepTime {b : α → Bool} (hp : NatTime x p) (hj : NatTime x j)
    (hw : Poly x label) (hb : BitTime x b) (hr : Poly x (fun i => code (r i))) :
    Poly x (fun i => code (update (p i) (j i) (label i) (b i) (r i))) := by
  obtain ⟨a,t⟩ := fieldsTime hr
  have c (k : ℕ) : NatTime x (fun _ => k) := constant _ _
  have u : NatTime x (fun i => if p i = 0 then j i else j i-1) := by
    simp only [NatTime,apply_ite encodeNat]
    simpa only [decide_eq_true_eq] using conditional (equal _ _ hp (c 0)) hj (diff hj (c 1))
  have v := concat a (consTime u t)
  have z := concat (logic (· != ·) _ _ a (ProjectedCensusFV2BitTab.read hw hj)) t
  have e (i : α) : code (update (p i) (j i) (label i) (b i) (r i)) =
      if b i then
        if p i ≤ j i then [(r i).constant] ++ nums ((if p i = 0 then j i else j i-1)::(r i).wires)
        else [(r i).constant != readWire (label i) (j i)] ++ nums (r i).wires
      else code (r i) := by
    cases b i <;> simp only [update] <;> split_ifs <;> first | rfl | omega
  simp only [e]
  have y := conditional hb (conditional (leTime hp hj) v z) hr
  simp only [decide_eq_true_eq] at y
  exact y

theorem time (hn : NatTime x n) (hp : NatTime x p) (hw : Poly x label) (hu : VT x u) :
    Poly x (fun i => code (affine (p i) (label i) (extend (u i)) (n i))) := by
  let st := fun i k => code (affine (p i) (label i) (extend (u i)) k)
  have c (k : ℕ) : NatTime x (fun _ => k) := constant _ _
  have cap := plus _ _ (ProjectedCensusFV2GaussTime.capacity hn) (c 1)
  apply iterate n st _ hn (constant _ (code zeroRow)) cap
  · intro i k hk
    have t := bound (p := p i) (label i) (extend (u i)) k (n i) (by omega)
    simp only [st,encodeNat,List.length_append,List.length_replicate,List.length_singleton]
    omega
  · obtain ⟨a,b⟩ := fields x n st
    have v := coord (n := fun q : Index n => n q.val.1) (z := fun q => u q.val.1)
      (context hu) a
    exact stepTime (p := fun q : Index n => p q.val.1) (label := fun q => label q.val.1)
      (r := fun q => affine (p q.val.1) (label q.val.1) (extend (u q.val.1)) q.val.2)
      (context hp) a (context hw) v b

end ProjectedCensusFV2AffineTime

#print axioms ProjectedCensusFV2AffineTime.update
#print axioms ProjectedCensusFV2AffineTime.stepTime
#print axioms ProjectedCensusFV2AffineTime.time
