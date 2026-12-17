module
public import Research.Combinatorics.ProjectedCensusFV2Halve

@[expose] public section
namespace ProjectedCensusFV2WidthScan
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
variable {α : Type} {x : α → Word}

open ProjectedCensusFV2Halve
open ProjectedCensusFV2Envelope (bits)

def count (n : ℕ) := if n = 0 then 0 else n.log2+1

theorem recur (n : ℕ) : count n = inc n + count (n/2) := by
  match n with
  | 0 | 1 => rfl
  | n+2 =>
    unfold count inc
    rw [Nat.log2_def (n+2)]
    split_ifs <;> omega

def remn (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j+1 => remn n j / 2

theorem residual (n j : ℕ) : remn n j ≤ n-j ∧ count (remn n j) ≤ count n := by
  induction j with
  | zero => simp [remn]
  | succ j ih =>
    have := recur (remn n j)
    rw [remn]
    omega

def config (n j : ℕ) := layout (remn n j) (count n - count (remn n j))

theorem advance (n j : α → ℕ) :
    Poly (fun i => config (n i) (j i)) (fun i => config (n i) (j i+1)) := by
  have e (i : α) : count (n i) - count (remn (n i) (j i+1)) =
      inc (remn (n i) (j i)) + (count (n i) - count (remn (n i) (j i))) := by
    have := recur (remn (n i) (j i))
    have h := (residual (n i) (j i)).2
    rw [remn]
    omega
  simp only [config,e]
  simp only [remn]
  exact transition _ _

theorem measure (n : α → ℕ) :
    Poly (fun i => encodeNat (n i)) (fun i => encodeNat (count (n i))) := by
  have h := bounded n (fun i => config (n i)) (2*input+3)
    (by
      intro i j _
      have hr := (residual (n i) j).1
      have hc : count (n i) ≤ n i + 1 := by
        unfold count; have := Nat.log2_le_self (n i); split <;> omega
      change _ ≤ 2*(encodeNat (n i) ++ config (n i) 0).length+3
      simp [config,layout,encodeNat,remn]; omega)
    (advance (α := {a : α × ℕ // a.2 < n a.1}) (fun a => n a.val.1) (fun a => a.val.2))
  have last (k : ℕ) : config k k = layout 0 (count k) := by
    have r : remn k k = 0 := by have := residual k k; omega
    simp [config,r,count]
  have startEq (k : ℕ) : config k 0 = layout k 0 := by simp [config,remn]
  simp only [last,startEq,layout] at h
  have p := ident (fun i => encodeNat (n i))
  exact (ProjectedCensusFV2UnaryParts.pieces (fun _ => 0) _
    (thenRun (concat p (concat p (constant _ (encodeNat 0)))) h)).2

theorem width (n : α → ℕ) :
    Poly (fun i => encodeNat (n i)) (fun i => encodeNat (bits (n i))) := by
  have e (k : ℕ) : encodeNat (k+2) = [true,true] ++ encodeNat k := by
    simp only [encodeNat,List.replicate_succ]; rfl
  have h := measure (fun i => n i+2)
  simp only [e,show ∀ k, count (k+2) = bits k by intro k; simp [count,bits]] at h
  exact thenRun (concat (constant _ [true,true]) (ident _)) h
end ProjectedCensusFV2WidthScan

#print axioms ProjectedCensusFV2WidthScan.count
#print axioms ProjectedCensusFV2WidthScan.recur
#print axioms ProjectedCensusFV2WidthScan.remn
#print axioms ProjectedCensusFV2WidthScan.residual
#print axioms ProjectedCensusFV2WidthScan.config
#print axioms ProjectedCensusFV2WidthScan.advance
#print axioms ProjectedCensusFV2WidthScan.measure
#print axioms ProjectedCensusFV2WidthScan.width
