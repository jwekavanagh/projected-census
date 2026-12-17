module
public import Research.Combinatorics.ProjectedCensusFV2SeedList
public import Research.Combinatorics.ProjectedCensusFV2PadMachine

@[expose] public section
namespace ProjectedCensusFV2PaddedEval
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



open ProjectedCensusFV2EveryTime (inputs)
open ProjectedCensusFV2EncodedLoop (expand transform)
open ProjectedCensusFV2Exact (dimension)
open ProjectedCensusFV2Explicit (order parameters family)
open ProjectedCensusFV2Search (vectors vectors_length)
open ProjectedCensusFV2ModulusTime (Points outer inner)
open ProjectedCensusFV2Hash (seeds)
open ProjectedCensusFV2HashSpec (applySeed family_eq)
open ProjectedCensusFV2CubeTime (build)

open ProjectedCensusFV2PadMachine (stage rounds padded)
open ProjectedCensusFV2Envelope (bits clock exponent clock_transfer)
open ProjectedCensusFV2SeedTime (double)

def pad (x : α → Word) (a A : ℕ) (i : α) := padded a A (x i)

theorem initialWord (w : Word) (n : ℕ) : ∃ t, stage w n = entry w ++ t := by
  induction n with
  | zero => exact ⟨[],by simp [stage]⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    exact ⟨t ++ stage w n,by simp [stage,ht,List.append_assoc]⟩

theorem recover (x : α → Word) (a A : ℕ) : Poly (pad x a A) x := by
  choose t ht using fun i => initialWord (x i) (rounds a A (x i))
  rw [show pad x a A = (fun i => entry (x i) ++ t i) from funext ht]
  exact first x t

theorem capacity (a A : ℕ) (w : Word) : clock a A w.length ≤ (padded a A w).length := by
  rw [padded,ProjectedCensusFV2PadMachine.size]
  exact Nat.le_mul_of_pos_left _ (by omega)

theorem sufficient {a A : ℕ} {k : α → ℕ} (hk : NatTime (pad x a A) k)
    (h : ∀ i, k i ≤ A * bits (x i).length ^ a) :
    NatTime (pad x a A) (fun i => 2^k i) :=
  double hk (ProjectedCensusFV2UnaryMath.length _) (fun i =>
    (Nat.pow_le_pow_right (by decide) (h i)).trans (capacity a A (x i)))

theorem familyTime {d k : α → ℕ} (a A : ℕ)
    (hd : NatTime x d) (hk : NatTime x k)
    (h : ∀ i, k i ≤ A * bits (x i).length ^ a)
    (u : (i : α) → Fin (d i) → Bool) (hu : Poly x (fun i => List.ofFn (u i))) :
    Poly (pad x a A) (fun i => serialize ((family (d i) (k i)).map (fun f => word (f (u i))))) := by
  have p := recover x a A
  exact ProjectedCensusFV2SeedList.values (thenRun p hd) (thenRun p hk)
    (sufficient (thenRun p hk) h) u (thenRun p hu)

theorem machine {d k : Word → ℕ} (a A : ℕ) (ha : 1 ≤ a)
    (hd : NatTime id d) (hk : NatTime id k)
    (h : ∀ i : Word, k i ≤ A * bits i.length ^ a)
    (u : (i : Word) → Fin (d i) → Bool) (hu : Poly id (fun i => List.ofFn (u i))) :
    Time a (fun i => serialize ((family (d i) (k i)).map (fun f => word (f (u i))))) :=
  ProjectedCensusFV2PadMachine.consume (ProjectedCensusFV2PadMachine.time a A ha)
    (familyTime a A hd hk h u hu)

end ProjectedCensusFV2PaddedEval

#print axioms ProjectedCensusFV2PaddedEval.pad
#print axioms ProjectedCensusFV2PaddedEval.initialWord
#print axioms ProjectedCensusFV2PaddedEval.recover
#print axioms ProjectedCensusFV2PaddedEval.capacity
#print axioms ProjectedCensusFV2PaddedEval.sufficient
#print axioms ProjectedCensusFV2PaddedEval.familyTime
#print axioms ProjectedCensusFV2PaddedEval.machine
