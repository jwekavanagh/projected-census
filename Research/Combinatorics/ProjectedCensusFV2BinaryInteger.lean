module
public import Research.Combinatorics.ProjectedCensusFV2ExactMachine

@[expose] public section
namespace ProjectedCensusFV2BinaryInteger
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
open ProjectedCensusFV8G (word)
open ProjectedCensusFV8D (indexCode)
open ProjectedCensusFV2WidthScan (remn residual)
open ProjectedCensusFV2Halve (half halves)
open ProjectedCensusFV2IterationData (iterate fields)

theorem shift (n j : ℕ) : remn (n/2) j = remn n (j+1) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [remn,ih]; rfl

theorem cons (n j : ℕ) : word (j+1) n = (remn n j % 2 == 1) :: word j n := by
  induction j generalizing n with
  | zero => simp [word,indexCode,remn]
  | succ j ih =>
    have e (k t : ℕ) : word (k+1) t = word k (t/2) ++ [t%2 == 1] := by simp [word,indexCode]
    rw [e,ih,shift,e j n]
    rfl

theorem halvesTime {n : α → ℕ} (hn : NatTime x n) : NatTime x (fun i => n i / 2) := by
  have t := ProjectedCensusFV2Stream.linear half (fun _ => none) false [false,true]
    (by intro b; cases b <;> simp)
  simpa only [halves] using thenRun hn (applyTime _ t)

theorem parity {n : α → ℕ} (hn : NatTime x n) : BitTime x (fun i => n i % 2 == 1) := by
  have t := ProjectedCensusFV2UnaryMath.mul (fun _ => 2) _ (constant _ _) (halvesTime hn)
  have u := ProjectedCensusFV2UnaryEq.equal _ _ hn t
  have e (m : ℕ) : (!decide (m = 2*(m/2))) = (m%2 == 1) := by
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  simpa only [e] using logic (fun a _ => !a) _ _ u u

theorem binary {n b : α → ℕ} (hn : NatTime x n) (hb : NatTime x b) :
    Poly x (fun i => word (b i) (n i)) := by
  let s := fun i j => encodeNat (remn (n i) j) ++ word j (n i)
  have h : Poly x (fun i => s i (b i)) := by
    apply iterate b s _ hb (concat hn (constant _ [])) (concat hn hb)
    · intro i j hj
      have p := (residual (n i) j).1
      simp [s,encodeNat,word_length]
      omega
    · obtain ⟨u,v⟩ := pieces (fun a : Index b => remn (n a.val.1) a.val.2)
        (fun a => word a.val.2 (n a.val.1)) (fields x b s).2
      have e (i : α) (j : ℕ) : s i (j+1) = encodeNat (remn (n i) j/2) ++
          ((remn (n i) j % 2 == 1) :: word j (n i)) := by unfold s; rw [remn,cons]
      simp only [e]
      exact concat (halvesTime u) (concat (parity u) v)
  exact (pieces (fun i => remn (n i) (b i)) _ h).2

def numeral (n : ℕ) := word (n.log2+1) n

theorem numeralTime : Poly encodeNat numeral := by
  have h := ProjectedCensusFV2WidthScan.measure (fun n : ℕ => n)
  have z := ProjectedCensusFV2UnaryEq.equal (fun n : ℕ => n) (fun _ => 0)
    (ident encodeNat) (constant _ _)
  have e (n : ℕ) : encodeNat (n.log2+1) =
      if decide (n = 0) then encodeNat 1 else encodeNat (ProjectedCensusFV2WidthScan.count n) := by
    by_cases hn : n = 0 <;> simp [hn,ProjectedCensusFV2WidthScan.count]
  apply binary (n := id) (b := fun n => n.log2+1) (ident encodeNat)
  simp only [NatTime,e]
  exact conditional z (constant _ _) h

end ProjectedCensusFV2BinaryInteger

#print axioms ProjectedCensusFV2BinaryInteger.shift
#print axioms ProjectedCensusFV2BinaryInteger.cons
#print axioms ProjectedCensusFV2BinaryInteger.halvesTime
#print axioms ProjectedCensusFV2BinaryInteger.parity
#print axioms ProjectedCensusFV2BinaryInteger.binary
#print axioms ProjectedCensusFV2BinaryInteger.numeral
#print axioms ProjectedCensusFV2BinaryInteger.numeralTime
