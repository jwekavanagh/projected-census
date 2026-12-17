module
public import Research.Combinatorics.ProjectedCensusFV2EmitLayers

public import Research.Combinatorics.ProjectedCensusFV2GateFrame
@[expose] public section
namespace ProjectedCensusFV2EmitCells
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
open ProjectedCensusFV2GenerateCNF
open ProjectedCensusFV2EmitRule
variable {t j : α → ℕ}

open ProjectedCensusFV2EmitLayers (counter lift)

variable (q k : ℕ)

theorem forced (hj : U x j) (c : Cell) :
    Generates x (fun i => force q k (j i) c) := by
  unfold force addr
  exact clause 1 (fun _ => rfl) (last (small x 0) hj (initial q k c) true)

theorem choices (hj : U x j) : Generates x (fun i => free q k (j i)) := by
  unfold free addr
  have z := small x 0
  refine ⟨constant _ [true,true],?_⟩
  simp only [encodeClauses,List.append_nil,List.length_cons,List.length_nil]
  refine concat (concat (constant _ _) ?_) (concat (constant _ _) ?_)
  · apply put z hj
    apply put z hj
    exact last z hj _ _
  · apply put z hj
    exact last z (add hj 1) _ _

theorem forcedBit (hj : U x j) (b : α → Bool) (hb : Poly x (fun i => [b i])) :
    Generates x (fun i => force q k (j i) (some (b i))) := by
  refine ⟨constant _ [true],?_⟩
  apply ProjectedCensusFV2UnaryEq.branch b hb
  · simp only [show ∀ i : {a // b a = true}, b i.val = true from fun i => i.property]
    exact reindex (forced q k hj (some true)).2 (fun i : {a // b a = true} => i.val)
  · simp only [show ∀ i : {a // b a = false}, b i.val = false from fun i => i.property]
    exact reindex (forced q k hj (some false)).2 (fun i : {a // b a = false} => i.val)

theorem fromWord (y : α → Word) (hy : Poly x y) :
    Generates x (fun i => block (y i).length (fun z => force q k z (y i)[z]?)) := by
  let n := fun i => (y i).length
  refine blocks n (fun i z => force q k z (y i)[z]?) (thenRun hy
    (ProjectedCensusFV2UnaryMath.length _)) ?_
  let b := fun a : Index n => (y a.val.1)[a.val.2]'a.property
  have v := thenRun (params_spec x n).2 (reindex hy (fun a : Index n => a.val.1))
  have u := ProjectedCensusFV2SkipBits.drop _ _ (counter x n) v
  have e (a : Index n) : ((y a.val.1).drop a.val.2).take 1 = [b a] := by
    rw [List.drop_eq_getElem_cons a.property]
    rfl
  have z := thenRun u (ProjectedCensusFV2GateFrame.take 1 _)
  simp only [e] at z
  have w (a : Index n) : (y a.val.1)[a.val.2]? = some (b a) := List.getElem?_eq_getElem a.property
  simp only [w]
  exact forcedBit q k (counter x n) b z

end ProjectedCensusFV2EmitCells

#print axioms ProjectedCensusFV2EmitCells.forced
#print axioms ProjectedCensusFV2EmitCells.choices
#print axioms ProjectedCensusFV2EmitCells.forcedBit
#print axioms ProjectedCensusFV2EmitCells.fromWord
