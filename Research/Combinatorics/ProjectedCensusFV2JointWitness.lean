module
public import Research.Combinatorics.ProjectedCensusFV2ForcedBits

@[expose] public section
namespace ProjectedCensusFV2JointWitness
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
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}

open ProjectedCensusFV2ForcedBits

theorem block {m t : ℕ} (f : Fin t → ℕ → Bool) :
    ∃ u : Word, u.length = t*(m+1) ∧ ∀ i : Fin t, ∀ j ≤ m,
      u[i.val*(m+1)+j]?.getD false = f i j := by
  let g := fun k : Fin (t*(m+1)) => f
    ⟨k.val / (m+1),(Nat.div_lt_iff_lt_mul (by omega)).mpr k.isLt⟩ (k.val % (m+1))
  refine ⟨List.ofFn g,List.length_ofFn,?_⟩
  intro i j hj
  have hi := Nat.mul_le_mul_right (m+1) i.isLt
  rw [Nat.succ_mul] at hi
  have lt : i.val*(m+1)+j < (List.ofFn g).length := by rw [List.length_ofFn]; omega
  rw [List.getElem?_eq_getElem lt,Option.getD_some,List.getElem_ofFn]
  have h : j < m+1 := by omega
  simp [g,Nat.add_comm (i.val * (m+1)),Nat.add_mul_div_right _ _ (by omega : 0 < m+1),
    Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem exists_joint {t m : ℕ} {s : Batch t} {z : Bits t} (h : Forced s z)
    (fit : ∀ i, Fits m i.val (s i)) :
    ∃ u : Word, u.length = t*(m+1) ∧ joint m s u = true := by
  obtain ⟨w,hw⟩ := Classical.skolem.mp (fun i => (h i _).mpr rfl)
  obtain ⟨u,hu,e⟩ := block (m := m) (fun i : Fin t => fun j =>
    if j = 0 then bit (z i) else (w i)[j-1]?.getD false)
  refine ⟨u,hu,List.all_eq_true.mpr ?_⟩
  intro c hc
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  have hs : side m u i.val = bit (z i) := by simpa [side] using e i 0 (by omega)
  have ew : chunk m u i.val (s i (bit (z i))).n = w i := by
    unfold chunk
    apply List.ext_getElem
    · rw [List.length_ofFn,(hw i).1]
    intro j _ hj
    have le := (packet_size (fit i)).2 (bit (z i))
    have := (hw i).1
    rw [List.getElem_ofFn,Nat.add_assoc,e i (1+j) (by omega)]
    simp [List.getElem?_eq_getElem hj]
  change accepts m u i.val (s i) = true
  simp only [accepts,hs,ew]
  exact (acceptB_spec _ _ _ _).mpr (hw i)

end ProjectedCensusFV2JointWitness

#print axioms ProjectedCensusFV2JointWitness.block
#print axioms ProjectedCensusFV2JointWitness.exists_joint
