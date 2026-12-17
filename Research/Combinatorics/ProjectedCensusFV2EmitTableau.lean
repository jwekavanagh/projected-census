module
public import Research.Combinatorics.ProjectedCensusFV2EmitCells

@[expose] public section
namespace ProjectedCensusFV2EmitTableau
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

open ProjectedCensusFV2EmitLayers (counter lift bodyTime)
open ProjectedCensusFV2EmitCells (fromWord choices forced)
open ProjectedCensusFV2InitialCNF (initCNF formula)
open ProjectedCensusFV2CanonicalCNF (instanceOf)

variable {w : α → ℕ}

theorem initTime (q k : ℕ) (y : α → Word) (hy : Poly x y) (hw : U x w) (ht : U x t) :
    Generates x (fun i => initCNF q k (y i) (w i) (t i)) := by
  let n := fun i => (y i).length
  have hn : U x n := thenRun hy (ProjectedCensusFV2UnaryMath.length _)
  let u := fun i => t i+1
  unfold initCNF
  refine join (join (fromWord q k y hy)
    (blocks w (fun i z => free q k (n i+z)) hw ?_))
    (blocks u (fun i z => force q k (n i+w i+z) none) (add ht 1) ?_)
  · exact choices (x := params x w) q k (j := fun a => n a.val.1+a.val.2) (plus _ _ (lift w hn) (counter x w))
  · have h : U x (fun i => n i+w i) := plus n w hn hw
    exact forced (x := params x u) q k (j := fun a => n a.val.1+w a.val.1+a.val.2)
      (plus _ _ (lift u h) (counter x u)) none

theorem machineTime (M : Table q k) (y : α → Word) (hy : Poly x y) (hw : U x w) (ht : U x t) :
    Poly x (fun i => instanceOf M (y i) (w i) (t i)) :=
  encoded _ (join (initTime q k y hy hw ht) (bodyTime M ht))

end ProjectedCensusFV2EmitTableau

#print axioms ProjectedCensusFV2EmitTableau.initTime
#print axioms ProjectedCensusFV2EmitTableau.machineTime
