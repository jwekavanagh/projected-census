module
public import Research.Combinatorics.ProjectedCensusFV2PointCover

@[expose] public section
namespace ProjectedCensusFV2LongField
open ProjectedCensusFV2Triple hiding index
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer hiding Table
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
open ProjectedCensusFV2Appendix (field cap)
open ProjectedCensusFV2ModulusTime (selectTime)
open ProjectedCensusFV2IterationData (iterate fields context inputAt)
open ProjectedCensusFV2ForcedTupleTime (list)
open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2UnaryEq (equal)
open ProjectedCensusFV2CoeffTime (leTime)
open ProjectedCensusFV2StepCases (splitTime)
variable {n k d : α → ℕ}

abbrev Dim := {t : ℕ // 0 < t}

def F (d : Dim) := (field d.val d.property).F

instance (d : Dim) : Field (F d) := (field d.val d.property).field
instance (d : Dim) : Fintype (F d) := (field d.val d.property).finite
instance (d : Dim) : DecidableEq (F d) := (field d.val d.property).dec

def raw {d : Dim} (u : F d) : Bits d.val := u
def code {d : Dim} (u : F d) := word (raw u)

theorem length {d : Dim} (u : F d) : (code u).length = d.val := List.length_ofFn

theorem card (d : Dim) : Fintype.card (F d) = 2^d.val :=
  ((Fintype.card_congr (show Fin (2^d.val) ≃ F d from (field d.val d.property).index)).symm.trans (Fintype.card_fin _))

variable {D : α → Dim}
abbrev FT (x : α → Word) {D : α → Dim} (a : (i : α) → F (D i)) :=
  Poly x (fun i => code (a i))

def Ready (x : α → Word) (D : α → Dim) :=
  NatTime x (fun i => (D i).val) ∧ NatTime x (fun i => 2^(D i).val)

theorem move (h : Ready x D) {β : Type} (r : β → α) {y : β → Word}
    (hy : Poly y (fun i => x (r i))) : Ready y (D ∘ r) :=
  ⟨thenRun hy (reindex h.1 r),thenRun hy (reindex h.2 r)⟩

variable {a c : (i : α) → F (D i)}

theorem zero (h : Ready x D) : FT x (fun i => (0 : F (D i))) :=
  ProjectedCensusFV2FieldWire.zero h.1

theorem one (h : Ready x D) : FT x (fun i => (1 : F (D i))) :=
  ProjectedCensusFV2FieldProduct.oneTime h.1

theorem add (ha : FT x a) (hc : FT x c) : FT x (fun i => a i + c i) :=
  ProjectedCensusFV2FieldWire.add (b := fun i => (D i).val)
    (v := fun i => raw (a i)) (w := fun i => raw (c i)) ha hc

theorem sub (ha : FT x a) (hc : FT x c) : FT x (fun i => a i - c i) := by
  have e (i : α) : a i - c i = a i + c i := by
    have h : (1 : F (D i)) + 1 = 0 := (field _ (D i).property).two
    have p : c i + c i = 0 := by simpa [add_mul] using congrArg (fun y => y * c i) h
    rw [sub_eq_add_neg,neg_eq_of_add_eq_zero_left p]
  simp only [e]
  exact add ha hc

theorem times (h : Ready x D) (ha : FT x a) (hc : FT x c) : FT x (fun i => a i * c i) :=
  ProjectedCensusFV2FieldProduct.product (v := fun i => raw (a i)) (w := fun i => raw (c i))
    (selectTime h.1 h.2) ha hc

theorem pow (h : Ready x D) (ha : FT x a) (hn : NatTime x n) :
    FT x (fun i => a i ^ n i) := by
  have e (i : α) (j : ℕ) : raw (a i ^ j) =
      (ProjectedCensusFV2Shift.mul (ProjectedCensusFV2Search.select (D i).val)
        (raw (a i)))^[j] (ProjectedCensusFV2Shift.unit (D i).val) := by
    induction j with
    | zero => rw [pow_zero]; rfl
    | succ j ih => rw [pow_succ',Function.iterate_succ_apply',← ih]; rfl
  simp only [FT,code,e]
  exact ProjectedCensusFV2FieldProduct.powers (v := fun i => raw (a i)) (selectTime h.1 h.2) ha hn

end ProjectedCensusFV2LongField

#print axioms ProjectedCensusFV2LongField.F
#print axioms ProjectedCensusFV2LongField.raw
#print axioms ProjectedCensusFV2LongField.code
#print axioms ProjectedCensusFV2LongField.length
#print axioms ProjectedCensusFV2LongField.card
#print axioms ProjectedCensusFV2LongField.Ready
#print axioms ProjectedCensusFV2LongField.move
#print axioms ProjectedCensusFV2LongField.zero
#print axioms ProjectedCensusFV2LongField.one
#print axioms ProjectedCensusFV2LongField.add
#print axioms ProjectedCensusFV2LongField.sub
#print axioms ProjectedCensusFV2LongField.times
#print axioms ProjectedCensusFV2LongField.pow
