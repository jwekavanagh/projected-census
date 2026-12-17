module
public import Research.Combinatorics.ProjectedCensusFV2SkipBits

@[expose] public section
namespace ProjectedCensusFV2RangeLoop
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

def row (f : α → ℕ → Word) (i : α) (j : ℕ) := (List.range j).flatMap (f i)

def stage (x : α → Word) (f : α → ℕ → Word) (i : α) (j : ℕ) :=
  encodeNat j ++ (entry (x i) ++ row f i j)

abbrev Index (n : α → ℕ) := {a : α × ℕ // a.2 < n a.1}

def params (x : α → Word) (n : α → ℕ) (a : Index n) := encodeNat a.val.2 ++ x a.val.1

def Pointwise (x : α → Word) (n : α → ℕ) (f : α → ℕ → Word) :=
  Poly (params x n) (fun a => f a.val.1 a.val.2)

theorem step (n : α → ℕ) (f : α → ℕ → Word) (h : Pointwise x n f) :
    Poly (fun a : Index n => stage x f a.val.1 a.val.2)
      (fun a => stage x f a.val.1 (a.val.2+1)) := by
  let j := fun a : Index n => a.val.2
  let y := fun a : Index n => x a.val.1
  let r := fun a : Index n => row f a.val.1 a.val.2
  let src := fun a : Index n => stage x f a.val.1 a.val.2
  obtain ⟨idx,body⟩ := pieces j (fun a => entry (y a) ++ r a) (ident src)
  have inputPart := thenRun body (first y r)
  have acc := thenRun body (second y r)
  have out := thenRun (concat idx inputPart) h
  have next := concat (constant src [true]) idx
  have e (a : Index n) : stage x f a.val.1 (a.val.2+1) =
      ([true] ++ encodeNat (j a)) ++ (entry (y a) ++ (r a ++ f a.val.1 a.val.2)) := by
    simp only [stage,row,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,encodeNat,List.replicate_succ,j,y,r]
    rfl
  simp only [e]
  exact concat next (pair inputPart (concat acc out))

theorem row_size (n : α → ℕ) (f : α → ℕ → Word) (h : Pointwise x n f) :
    ∃ p : Bound, ∀ i j, j ≤ n i → (row f i j).length ≤
      j * p.val (encodeNat (n i) ++ stage x f i 0).length := by
  obtain ⟨b,q,k,M,hM⟩ := h
  refine ⟨num b.coeff*(input+2)^b.deg,fun i j hj => ?_⟩
  induction j with
  | zero => simp [row]
  | succ j ih =>
    have e := (hM ⟨(i,j),hj⟩).2
    let z := params x n ⟨(i,j),hj⟩
    have le : z.length ≤ (encodeNat (n i) ++ stage x f i 0).length := by
      have l : ∀ w : Word, w.length ≤ (entry w).length := by
        intro w; induction w <;> simp [entry]; omega
      have := l (x i)
      simp [z,params,encodeNat,stage]; omega
    have bound : (f i j).length ≤ b.coeff*((encodeNat (n i) ++ stage x f i 0).length+2)^b.deg := by
      change result M (b.val z.length) z = f i j at e
      rw [← e]
      exact (ProjectedCensusFV2Composition.length M _ _).trans ((b.valid _).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le _) _)))
    rw [row,List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (by omega)) bound

theorem generate (n : α → ℕ) (f : α → ℕ → Word) (hn : Poly x (fun i => encodeNat (n i)))
    (h : Pointwise x n f) : Poly x (fun i => row f i (n i)) := by
  obtain ⟨p,hp⟩ := row_size n f h
  have le (i : α) (j : ℕ) (hj : j ≤ n i) : (stage x f i j).length ≤
      (input+input*p : Bound).val (encodeNat (n i) ++ stage x f i 0).length := by
    let m := (encodeNat (n i) ++ stage x f i 0).length
    have u : j ≤ m := by simp [m,encodeNat]; omega
    have a := (hp i j hj).trans (Nat.mul_le_mul_right _ u)
    change _ ≤ m + m*p.val m
    have b : (encodeNat j).length + (entry (x i)).length ≤ m := by
      simp [m,stage,encodeNat]; omega
    rw [stage,List.length_append,List.length_append,← Nat.add_assoc]
    exact Nat.add_le_add b a
  have loop := bounded n (stage x f) (input+input*p) le (step n f h)
  have init : Poly x (fun i => stage x f i 0) := by
    simpa only [stage,row,List.range_zero,List.flatMap_nil,List.append_nil] using
      concat (constant x (encodeNat 0)) (escape x)
  have done := thenRun (concat hn init) loop
  exact thenRun (pieces n (fun i => entry (x i) ++ row f i (n i)) done).2 (second _ _)

end ProjectedCensusFV2RangeLoop

#print axioms ProjectedCensusFV2RangeLoop.row
#print axioms ProjectedCensusFV2RangeLoop.stage
#print axioms ProjectedCensusFV2RangeLoop.params
#print axioms ProjectedCensusFV2RangeLoop.Pointwise
#print axioms ProjectedCensusFV2RangeLoop.step
#print axioms ProjectedCensusFV2RangeLoop.row_size
#print axioms ProjectedCensusFV2RangeLoop.generate
