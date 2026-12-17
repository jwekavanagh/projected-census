module
public import Research.Combinatorics.ProjectedCensusFV2ModulusTime
public import Research.Combinatorics.ProjectedCensusFV2HashSpec
public import Research.Combinatorics.ProjectedCensusFV2WidthScan

@[expose] public section
namespace ProjectedCensusFV2SeedTime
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


open ProjectedCensusFV2Exact (dimension dimension_bounds)
open ProjectedCensusFV2WidthScan (count measure)
open ProjectedCensusFV2IterationData (iterate fields)
open ProjectedCensusFV2ConvolutionTime (diff)
open ProjectedCensusFV2UnaryMath (mul power)
open ProjectedCensusFV2HashSpec (applySeed)

theorem clog (n : ℕ) : Nat.clog 2 (max 1 n) = count (n-1) := by
  by_cases hn : n ≤ 1
  · simp [max_eq_left hn,count,Nat.sub_eq_zero_of_le hn]
  have h : n-1 ≠ 0 := by omega
  rw [max_eq_right (by omega : 1 ≤ n),count,ite_eq_right h]
  apply le_antisymm
  · apply Nat.clog_le_of_le_pow
    have := Nat.lt_log2_self (n := n-1)
    omega
  · apply (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr
    have := Nat.log2_self_le (n := n-1) h
    omega

theorem double {u : α → ℕ} (hb : NatTime x b) (hu : NatTime x u)
    (le : ∀ i, 2^b i ≤ u i) : NatTime x (fun i => 2^b i) := by
  let s := fun (_ : α) j => List.replicate (2^j) true
  have r : Poly x (fun i => s i (b i)) := by
    apply iterate b s _ hb (constant _ [true]) hu
    · intro i j hj
      have := (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans (le i)
      simp [s,encodeNat]
      omega
    · have eq (i : α) (j : ℕ) : s i (j+1) = s i j ++ s i j := by
        simp only [s,pow_succ,Nat.mul_two,List.replicate_add]
      simp only [eq]
      exact concat (fields x b s).2 (fields x b s).2
  exact concat r (constant _ [false])

variable {d k : α → ℕ}

theorem dims (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i)) :
    NatTime x (fun i => dimension (d i) (k i)) ∧
    NatTime x (fun i => 2^dimension (d i) (k i)) := by
  have one : NatTime x (fun _ => 1) := constant _ _
  have two : NatTime x (fun _ => 2) := constant _ _
  have h : NatTime x (fun i => dimension (d i) (k i)) := by
    simp only [dimension,clog]
    exact plus _ _ (plus _ _ two (thenRun (diff hd one) (measure _))) (mul _ _ hk two)
  refine ⟨h,double h (mul _ _ (mul _ _ (show NatTime x (fun _ => 8) from constant _ _)
    (plus _ _ hd one)) (power _ hp 2)) ?_⟩
  intro i
  exact (dimension_bounds _ _).2.2.trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))

theorem run (hd : NatTime x d) (hk : NatTime x k) (hp : NatTime x (fun i => 2^k i))
    (a c : (i : α) → Bits (dimension (d i) (k i))) (u : (i : α) → Fin (d i) → Bool)
    (ha : FieldTime x a) (hc : FieldTime x c) (hu : Poly x (fun i => List.ofFn (u i))) :
    FieldTime (b := k) x (fun i => applySeed (d i) (k i) (a i) (c i) (u i)) := by
  obtain ⟨hb,hn⟩ := dims hd hk hp
  exact ProjectedCensusFV2HashValue.hashTime u (fun i => (dimension_bounds (d i) (k i)).1)
    (ProjectedCensusFV2ModulusTime.selectTime hb hn) ha hc hu hk

end ProjectedCensusFV2SeedTime

#print axioms ProjectedCensusFV2SeedTime.clog
#print axioms ProjectedCensusFV2SeedTime.double
#print axioms ProjectedCensusFV2SeedTime.dims
#print axioms ProjectedCensusFV2SeedTime.run
