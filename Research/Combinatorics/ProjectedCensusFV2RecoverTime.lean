module
public import Research.Combinatorics.ProjectedCensusFV2ExtractTime

@[expose] public section
namespace ProjectedCensusFV2RecoverTime
open ProjectedCensusFV2Triple hiding index
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer hiding Table
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly hiding carry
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
open ProjectedCensusFV2FieldWire (word FieldTime)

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
open ProjectedCensusFV2LongField (Dim F raw code FT Ready move zero one add sub times pow)
variable {D : α → Dim} {a c : (i : α) → F (D i)}
open ProjectedCensusFV2LongOperations (same choose divide sum elements)
open ProjectedCensusFV2MatrixTime (IT)

open ProjectedCensusFV2WordArray (array build space arraySize spaceTime constTime inc carry)
open ProjectedCensusFV2GridTime (Cell Grid LTm coords loc matrix make access)
open ProjectedCensusFV2RootTable (Table Models translate columns orderX child reduce)
open ProjectedCensusFV2EquationStep (agree)
variable {A : (i : α) → Table (F (D i))}
open ProjectedCensusFV2DenseTime (DT dense transport read construct)
open ProjectedCensusFV2RootSearch (test leaf)
open ProjectedCensusFV2SolveTime (point points)
open ProjectedCensusFV2Long (table table_spec pairs recover long_room)
open ProjectedCensusFV2Interpolation (outer outer_ne powers interpolate long_interpolation)
open ProjectedCensusFV2RowTime (VT)
open ProjectedCensusFV2LongField (card)
variable {P : (i : α) → List (F (D i) × F (D i))}

theorem toDense {u : (i : α) → Cell (k i+1) (b i+1) → F (D i)}
    (hu : VT x u) : DT x k b (fun i => table (u i)) := by
  constructor
  · refine agree hu ?_
    intro i
    unfold ProjectedCensusFV2RowTime.vector dense
    apply congrArg matrix
    funext p
    simp [table,Nat.le_of_lt_succ p.1.isLt,Nat.le_of_lt_succ p.2.isLt]
  intro i
  funext m n
  simp +contextual [ProjectedCensusFV2RootTable.pack,table]

theorem time (h : Ready x D) (hn : NatTime x n) (hd : NatTime x d)
    (hp : Poly x (fun i => points (P i)))
    (bound : ∀ i, (P i).length ≤ Fintype.card (F (D i)) * n i)
    (small : ∀ i, 4*n i*d i < Fintype.card (F (D i)) / 2) :
    Poly x (fun i => serialize (recover (n i) (d i) (P i)).1) := by
  have hb : NatTime x (fun i => Fintype.card (F (D i)) / 2) := by
    simp only [card]
    exact ProjectedCensusFV2RoundTime.quotient h.2 (constTime _ 2) (fun _ => by decide)
  have u := ProjectedCensusFV2InterpolateTime.time h hn (inc hb) (fun _ => Nat.succ_pos _) hp
  exact ProjectedCensusFV2ExtractTime.time h (mul _ _ (constTime _ 4) hn) hb hd
    (toDense u) (fun _ => table_spec _)
    (fun i => outer_ne _ (long_interpolation _ _ _ (bound i) (small i)).1)

theorem capTime (h : Ready x D) : NatTime x (fun i => cap (D i).val) := by
  let q := fun i => 2^(D i).val
  have e (i : α) : cap (D i).val =
      ((Finset.range (q i)).filter (fun j => decide ((j+1)^4 ≤ q i) = true)).card := by
    have u : (Finset.range (q i)).filter (fun j => decide ((j+1)^4 ≤ q i) = true) =
        Finset.range (cap (D i).val) := by
      ext j
      simp only [q,Finset.mem_filter,Finset.mem_range,decide_eq_true_eq,
        ← ProjectedCensusFV2Appendix.cap_spec]
      have le : cap (D i).val ≤ 2^(D i).val :=
        (Nat.sqrt_le_self _).trans (Nat.sqrt_le_self _)
      omega
    rw [u,Finset.card_range]
  simp only [e]
  apply ProjectedCensusFV2IncidenceTime.count _ h.2
  exact leTime (power _ (inc (params_spec x q).1) 4) (lift h.2)

end ProjectedCensusFV2RecoverTime

#print axioms ProjectedCensusFV2RecoverTime.toDense
#print axioms ProjectedCensusFV2RecoverTime.time
#print axioms ProjectedCensusFV2RecoverTime.capTime
