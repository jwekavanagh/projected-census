module
public import Research.Combinatorics.ProjectedCensusFV2BalancedConstruction

@[expose] public section
namespace ProjectedCensusFV2AffineWire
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

def nums (l : List ℕ) := serialize (l.map encodeNat)
def code (r : Row) := r.constant :: nums r.wires
def rows (l : List Row) := serialize (l.map code)

theorem serial_inj : Function.Injective serialize := by
  intro l t h
  have e := ProjectedCensusFV2Envelope.reply_roundtrip l (l.length+t.length) (by omega)
  rw [h,ProjectedCensusFV2Envelope.reply_roundtrip t _ (by omega)] at e
  exact (Option.some.inj e).symm

theorem map_inj {β γ : Type} {f : β → γ} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l
  induction l with
  | nil => intro t; cases t <;> simp
  | cons a l ih =>
    intro t
    cases t with
    | nil => simp
    | cons b t =>
      simp only [List.map_cons,List.cons.injEq]
      exact fun h => ⟨hf h.1,ih h.2⟩

theorem code_inj : Function.Injective code := by
  have e : Function.Injective encodeNat := by
    intro a b h
    simpa [encodeNat] using congrArg List.length h
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simp only [code,nums,List.cons.injEq] at h
  rw [h.1,map_inj e (serial_inj h.2)]

theorem rows_inj : Function.Injective rows :=
  serial_inj.comp (map_inj code_inj)

theorem fieldsTime (h : Poly x (fun i => code (r i))) :
    BitTime x (fun i => (r i).constant) ∧ Poly x (fun i => nums (r i).wires) := by
  refine ⟨?_,thenRun h (ProjectedCensusFV2SkipBits.tail _)⟩
  exact ProjectedCensusFV2BitTab.read h (n := fun _ => 0) (constant _ _)

theorem consTime {l : α → List ℕ} (hj : NatTime x j) (hl : Poly x (fun i => nums (l i))) :
    Poly x (fun i => nums (j i :: l i)) :=
  concat (constant _ [true]) (pair hj hl)

theorem numsBound (n : ℕ) (l : List ℕ) (h : ∀ j ∈ l, j < n) :
    (nums l).length ≤ l.length*(2*n+2)+1 := by
  induction l with
  | nil => simp [nums,serialize]
  | cons a l ih =>
    have t := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have u := h a List.mem_cons_self
    unfold nums at *
    simp only [List.map_cons,serialize,List.length_cons,List.length_append,entry_length,
      encodeNat,List.length_replicate,List.length_nil,Nat.succ_mul l.length] at *
    omega

theorem bound {p : ℕ} (w : Word) (a : ℕ → Bool) (k n : ℕ) (le : k ≤ n) :
    (code (affine p w a k)).length ≤ n*(2*n+2)+2 := by
  obtain ⟨l,h⟩ := ProjectedCensusFV2Inverse.affine_bound p w a k
  have e := numsBound n (affine p w a k).wires (fun j hj => lt_of_lt_of_le (h j hj).1 le)
  have t := Nat.mul_le_mul_right (2*n+2) (l.trans le)
  rw [code,List.length_cons]
  omega

end ProjectedCensusFV2AffineWire

#print axioms ProjectedCensusFV2AffineWire.nums
#print axioms ProjectedCensusFV2AffineWire.code
#print axioms ProjectedCensusFV2AffineWire.rows
#print axioms ProjectedCensusFV2AffineWire.serial_inj
#print axioms ProjectedCensusFV2AffineWire.map_inj
#print axioms ProjectedCensusFV2AffineWire.code_inj
#print axioms ProjectedCensusFV2AffineWire.rows_inj
#print axioms ProjectedCensusFV2AffineWire.fieldsTime
#print axioms ProjectedCensusFV2AffineWire.consTime
#print axioms ProjectedCensusFV2AffineWire.numsBound
#print axioms ProjectedCensusFV2AffineWire.bound
