module
public import Research.Combinatorics.ProjectedCensusFV2AddrInit

@[expose] public section
namespace ProjectedCensusFV2Address
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)

theorem combine (x y : Word) :
    msbValue (x ++ y) = msbValue x * 2^y.length + msbValue y := by
  induction x with
  | nil => simp [msbValue]
  | cons b x ih =>
    cases b <;> simp [msbValue,ih,pow_add,add_mul,add_assoc]

theorem part (x : Word) (j : ℕ) : msbValue (x.take j) ≤ msbValue x := by
  have e := combine (x.take j) (x.drop j)
  rw [List.take_append_drop] at e
  rw [e]
  exact (Nat.le_mul_of_pos_right _ (by positivity)).trans (Nat.le_add_right _ _)

def state (x y : Word) (j : ℕ) :=
  encodeNat (msbValue (x.take j)) ++ (x.drop j ++ y)

theorem step {α : Type} (x y : α → Word) (j : α → ℕ) (h : ∀ i, j i < (x i).length) :
    Poly (fun i => state (x i) (y i) (j i)) (fun i => state (x i) (y i) (j i+1)) := by
  let bit := fun i => (x i)[j i]'(h i)
  have e (i : α) : (x i).drop (j i) = bit i :: (x i).drop (j i+1) :=
    List.drop_eq_getElem_cons (h i)
  have f (i : α) : msbValue ((x i).take (j i+1)) =
      ProjectedCensusFV2AddrStep.next (msbValue ((x i).take (j i))) (bit i) := by
    rw [List.take_add_one,List.getElem?_eq_getElem (h i),Option.toList_some,combine]
    unfold bit ProjectedCensusFV2AddrStep.next
    simp [msbValue,mul_comm]
  simp only [state,e,f,List.cons_append]
  exact ProjectedCensusFV2AddrStep.stepPoly _ _ _

theorem unary {α : Type} (x y : α → Word) (h : ∀ i, msbValue (x i) ≤ (y i).length) :
    Poly (fun i => encodeNat (x i).length ++ (x i ++ y i))
      (fun i => encodeNat (msbValue (x i)) ++ y i) := by
  have rep := bounded (fun i => (x i).length) (fun i => state (x i) (y i)) (2*input)
    (by
      intro i j _
      have hp := part (x i) j
      have := h i
      change _ ≤ 2*(encodeNat (x i).length ++ state (x i) (y i) 0).length
      simp [state,encodeNat,msbValue]
      omega)
    (step (α := {a : α × ℕ // a.2 < (x a.1).length}) (fun a => x a.val.1) (fun a => y a.val.1) (fun a => a.val.2) (fun a => a.property))
  simp only [state,List.take_length,List.drop_length,List.nil_append] at rep
  exact thenRun (ProjectedCensusFV2AddrInit.initPoly (fun i => (x i).length) (fun i => x i ++ y i)) rep
end ProjectedCensusFV2Address

#print axioms ProjectedCensusFV2Address.combine
#print axioms ProjectedCensusFV2Address.part
#print axioms ProjectedCensusFV2Address.state
#print axioms ProjectedCensusFV2Address.step
#print axioms ProjectedCensusFV2Address.unary
