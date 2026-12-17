module
public import Research.Combinatorics.ProjectedCensusFV2CanonicalCNF

public import Research.Combinatorics.ProjectedCensusFV2UnaryEq
@[expose] public section
namespace ProjectedCensusFV2GenerateCNF
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}
open ProjectedCensusFV2Neighborhood
open ProjectedCensusFV8D (Lit Clause CNF clauseSat cnfSat cnf_append encodeCNF encodeLits encodeClauses)
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV2FactIndex (index complete alphabet cells cells_all)
open ProjectedCensusFV2TableauRules
open ProjectedCensusFV2TableauRun
open ProjectedCensusFV2CertificateRow
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV2PairPoly (concat constant applyTime ident)
open ProjectedCensusFV2RangeLoop (Index params generate row)
open ProjectedCensusFV2UnaryMath (params_spec mul power)
open ProjectedCensusFV2SkipBits (plus)
variable {α : Type} {x : α → Word}

def Generates (x : α → Word) (F : α → CNF) :=
  Poly x (fun i => List.replicate (F i).length true) ∧ Poly x (fun i => encodeClauses (F i))

theorem encoded (F : α → CNF) (h : Generates x F) :
    Poly x (fun i => ProjectedCensusFV2CanonicalCNF.serialize (F i)) :=
  concat (concat (thenRun h.2 (ProjectedCensusFV2UnaryMath.length _))
    (concat h.1 (constant _ [false]))) h.2

theorem fixed (x : α → Word) (F : CNF) : Generates x (fun _ => F) :=
  ⟨constant _ _,constant _ _⟩

theorem append_eq (a b : CNF) :
    encodeClauses (a ++ b) = encodeClauses a ++ encodeClauses b := by
  induction a <;> simp_all [encodeClauses,List.append_assoc]

theorem join {F G : α → CNF} (h : Generates x F) (g : Generates x G) :
    Generates x (fun i => F i ++ G i) := by
  unfold Generates
  simp only [List.length_append,List.replicate_add,append_eq]
  exact ⟨concat h.1 g.1,concat h.2 g.2⟩

theorem family {β : Type} (l : List β) (F : α → β → CNF)
    (h : ∀ b, Generates x (fun i => F i b)) : Generates x (fun i => l.flatMap (F i)) := by
  induction l with
  | nil => exact fixed _ []
  | cons b l ih =>
    simp only [List.flatMap_cons]
    exact join (h b) ih

theorem blocks (n : α → ℕ) (F : α → ℕ → CNF) (hn : Poly x (fun i => encodeNat (n i)))
    (h : Generates (params x n) (fun a => F a.val.1 a.val.2)) :
    Generates x (fun i => block (n i) (F i)) := by
  have e (i : α) (j : ℕ) :
      List.replicate (block j (F i)).length true =
        row (fun a b => List.replicate (F a b).length true) i j ∧
      encodeClauses (block j (F i)) = row (fun a b => encodeClauses (F a b)) i j := by
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      unfold block row at *
      simp only [List.range_succ,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.length_append,List.replicate_add,append_eq,ih.1,ih.2,and_self]
  unfold Generates
  simp only [fun i => (e i (n i)).1,fun i => (e i (n i)).2]
  exact ⟨generate n _ hn h.1,generate n _ hn h.2⟩

theorem clause {c : α → Clause} (m : ℕ) (size : ∀ i, (c i).length = m)
    (h : Poly x (fun i => encodeLits (c i))) : Generates x (fun i => [c i]) := by
  refine ⟨constant _ [true],?_⟩
  simp only [encodeClauses,size,List.append_nil]
  exact concat (constant _ _) h

theorem cons (n : α → ℕ) (p : Bool) (c : α → Clause) (hn : Poly x (fun i => encodeNat (n i)))
    (h : Poly x (fun i => encodeLits (c i))) :
    Poly x (fun i => encodeLits ((n i,p)::c i)) :=
  concat (concat hn (constant _ [p])) h

end ProjectedCensusFV2GenerateCNF

#print axioms ProjectedCensusFV2GenerateCNF.Generates
#print axioms ProjectedCensusFV2GenerateCNF.encoded
#print axioms ProjectedCensusFV2GenerateCNF.fixed
#print axioms ProjectedCensusFV2GenerateCNF.append_eq
#print axioms ProjectedCensusFV2GenerateCNF.join
#print axioms ProjectedCensusFV2GenerateCNF.family
#print axioms ProjectedCensusFV2GenerateCNF.blocks
#print axioms ProjectedCensusFV2GenerateCNF.clause
#print axioms ProjectedCensusFV2GenerateCNF.cons
