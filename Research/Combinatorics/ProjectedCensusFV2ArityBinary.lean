module
public import Research.Combinatorics.ProjectedCensusFV2BinaryInteger
public import Research.Combinatorics.ProjectedCensusFV2ExactEnumeration

@[expose] public section
namespace ProjectedCensusFV2ArityBinary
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

open ProjectedCensusFV2BinaryInteger (numeral numeralTime)
open ProjectedCensusFV2Envelope (bits)
open ProjectedCensusFV2UnaryMath (mul power)
open ProjectedCensusFV2ExactMachine (ArityTime)
open ProjectedCensusFV2ExactEnumeration (HasExact)
open ProjectedCensusFV2TupleClock (Costed comparator)
open ProjectedCensusFV2Bridge (answer)
open ProjectedCensusFV2Masks (ExactAt)

def Computes (K : ℕ → ℕ) := ∃ f, Time 1 f ∧ ∀ n, f (numeral n) = numeral (K n)

theorem convert {K : ℕ → ℕ} (t : Computes K) (A a N : ℕ)
    (g : ∀ H ≥ N, K H ≤ A*bits H^a) : ArityTime K := by
  obtain ⟨f,u,e⟩ := t
  have p := thenRun numeralTime (applyTime _ u)
  simp only [e] at p
  have finite (b : ℕ) : ∃ L, ∀ n < b, K n ≤ L := by
    induction b with
    | zero => exact ⟨0,by intros; omega⟩
    | succ b ih =>
      obtain ⟨L,hL⟩ := ih
      refine ⟨L+K b,fun n hn => ?_⟩
      by_cases he : n = b
      · subst n; omega
      have := hL n (by omega)
      omega
  obtain ⟨L,hL⟩ := finite N
  have h := ProjectedCensusFV2WidthScan.width (fun n : ℕ => n)
  have z := plus (fun _ => L) _ (constant _ _)
    (mul (fun _ => A) _ (constant _ _) (power _ h a))
  let y := fun n => encodeNat (L+A*bits n^a)
  have val (n : ℕ) : msbValue (numeral (K n)) = K n := word_value _ _ Nat.lt_log2_self
  have le (n : ℕ) : msbValue (numeral (K n)) ≤ (y n).length := by
    rw [val]
    simp only [y,encodeNat,List.length_append,List.length_replicate,List.length_singleton]
    rcases Nat.lt_or_ge n N with hn|hn
    · have := hL n hn
      omega
    · have := g n hn
      omega
  have r := thenRun (concat (thenRun p (ProjectedCensusFV2UnaryMath.length _)) (concat p z))
    (ProjectedCensusFV2Address.unary (fun n => numeral (K n)) y le)
  simp only [val] at r
  exact (pieces K y r).1

theorem exactInput (K : ℕ → ℕ) (a A N : ℕ) (t : Computes K)
    (g : ∀ H ≥ N, 1 ≤ K H ∧ K H ≤ A*bits H^a)
    {q k B : ℕ} {M : Table q k} (cost : Costed M B)
    (ok : ∀ H ≥ N, ExactAt H (K H) (fun i v => v i) (answer (comparator M B))) :
    HasExact a :=
  ⟨K,A,N,q,k,B,M,convert t A a N (fun H h => (g H h).2),g,cost,ok⟩

theorem published (K : ℕ → ℕ) (a N : ℕ) (ha : 1 ≤ a) (t : Computes K)
    (c : ℝ) (hc : 0 < c)
    (g : ∀ H ≥ N, 1 ≤ K H ∧ (K H : ℝ) ≤ c*(ProjectedCensusFV2Logarithm.log H)^a)
    {q k B : ℕ} {M : Table q k} (cost : Costed M B)
    (ok : ∀ H ≥ N, ExactAt H (K H) (fun i v => v i) (answer (comparator M B))) :
    ∃ f C, 0 < C ∧ Within (fun n => 2^ProjectedCensusFV2Logarithm.threshold C a n) f ∧
      ProjectedCensusFV2ThresholdEnumeration.Lists f ∧ ProjectedCensusFV2WireAPI.Singleton f := by
  apply ProjectedCensusFV2ExactEnumeration.quantitative a ha
  refine exactInput K a (Nat.ceil c) N t ?_ cost ok
  intro H h
  refine ⟨(g H h).1,Nat.le_trans ?_ (ProjectedCensusFV2Logarithm.growth c hc a H)⟩
  exact Nat.cast_le.mp ((g H h).2.trans (Nat.le_ceil _))

end ProjectedCensusFV2ArityBinary

#print axioms ProjectedCensusFV2ArityBinary.Computes
#print axioms ProjectedCensusFV2ArityBinary.convert
#print axioms ProjectedCensusFV2ArityBinary.exactInput
#print axioms ProjectedCensusFV2ArityBinary.published
