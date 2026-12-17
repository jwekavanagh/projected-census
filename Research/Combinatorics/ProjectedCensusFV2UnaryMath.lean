module
public import Research.Combinatorics.ProjectedCensusFV2RangeLoop

@[expose] public section
namespace ProjectedCensusFV2UnaryMath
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
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)

open ProjectedCensusFV2RangeLoop

def tally (_ : Unit) (_ : Bool) : Unit × Cell := ((),some true)

theorem counts (w : Word) :
    scan tally (fun _ => some false) () w = encodeNat w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons,encodeNat,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons true) ih

theorem length (x : α → Word) : Poly x (fun i => encodeNat (x i).length) := by
  simpa only [counts] using applyTime x
    (ProjectedCensusFV2Stream.linear tally (fun _ => some false) () [()] (by simp))

theorem params_spec (x : α → Word) (n : α → ℕ) :
    Poly (params x n) (fun a => encodeNat a.val.2) ∧ Poly (params x n) (fun a => x a.val.1) :=
  pieces (fun a : Index n => a.val.2) (fun a => x a.val.1) (ident (params x n))

theorem replicate (n : α → ℕ) (y : α → Word) (hn : Poly x (fun i => encodeNat (n i)))
    (hy : Poly x y) : Poly x (fun i => (List.replicate (n i) (y i)).flatten) := by
  have e (i : α) (j : ℕ) : row (fun a _ => y a) i j = (List.replicate j (y i)).flatten := by
    induction j with
    | zero => rfl
    | succ j ih =>
      unfold row at *
      rw [List.range_succ,List.flatMap_append,ih,List.replicate_succ',List.flatten_append]
      rfl
  have h := generate n (fun a _ => y a) hn (thenRun (params_spec x n).2
    (reindex hy (fun a : Index n => a.val.1)))
  simpa only [e] using h

theorem mul (n m : α → ℕ) (hn : Poly x (fun i => encodeNat (n i)))
    (hm : Poly x (fun i => encodeNat (m i))) :
    Poly x (fun i => encodeNat (n i * m i)) := by
  have u := thenRun hm (applyTime _ (ProjectedCensusFV2Stream.linear
    ProjectedCensusFV2SkipBits.ones (fun _ => none) () [()] (by simp)))
  simp only [ProjectedCensusFV2SkipBits.ones_eq] at u
  have r := replicate n _ hn u
  have e (a b : ℕ) : (List.replicate a (List.replicate b true)).flatten =
      List.replicate (a*b) true := by
    induction a with
    | zero => simp
    | succ a ih =>
      rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm,List.replicate_add]
  simp only [e] at r
  exact concat r (constant _ [false])

theorem power (n : α → ℕ) (hn : Poly x (fun i => encodeNat (n i))) (d : ℕ) :
    Poly x (fun i => encodeNat (n i ^ d)) := by
  induction d with
  | zero => simp only [pow_zero]; exact constant _ _
  | succ d ih => simp only [pow_succ]; exact mul _ _ ih hn


end ProjectedCensusFV2UnaryMath

#print axioms ProjectedCensusFV2UnaryMath.tally
#print axioms ProjectedCensusFV2UnaryMath.counts
#print axioms ProjectedCensusFV2UnaryMath.length
#print axioms ProjectedCensusFV2UnaryMath.params_spec
#print axioms ProjectedCensusFV2UnaryMath.replicate
#print axioms ProjectedCensusFV2UnaryMath.mul
#print axioms ProjectedCensusFV2UnaryMath.power
