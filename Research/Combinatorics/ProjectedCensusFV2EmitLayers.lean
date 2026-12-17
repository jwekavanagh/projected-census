module
public import Research.Combinatorics.ProjectedCensusFV2EmitRule

@[expose] public section
namespace ProjectedCensusFV2EmitLayers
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

theorem lift (n : α → ℕ) (ht : U x t) :
    U (params x n) (fun a => t a.val.1) :=
  thenRun (params_spec x n).2 (reindex ht (fun a : Index n => a.val.1))

theorem counter (x : α → Word) (n : α → ℕ) :
    U (params x n) (fun a => a.val.2) := (params_spec x n).1

theorem endRule (ht : U x t) (a : Symbol q k) :
    Generates x (fun i => finish (t i) a) := by
  by_cases h : a.2.1 = some true
  · simp only [finish,ite_eq_left h]
    exact fixed _ _
  · simp only [finish,ite_eq_right h]
    exact clause 1 (fun _ => rfl) (last ht (small _ 0) a false)

variable (M : Table q k)

theorem layerTime (ht : U x t) (hj : U x j) :
    Generates x (fun i => layer M (t i) (j i)) := by
  unfold layer
  refine join (join (groupTime M hj (small _ 0) _ _) (groupTime M hj (small _ 1) _ _))
    (blocks t (fun i z => group M (j i) (z+2) false false) ht ?_)
  exact groupTime M (lift t hj) (add (counter x t) 2) false false

theorem bodyTime (ht : U x t) : Generates x (fun i => body M (t i)) := by
  unfold body every
  exact join (blocks t (fun i => layer M (t i)) ht (layerTime M (lift t ht) (counter x t)))
    (family _ (fun i => finish (q := q) (k := k) (t i)) (endRule ht))

end ProjectedCensusFV2EmitLayers

#print axioms ProjectedCensusFV2EmitLayers.lift
#print axioms ProjectedCensusFV2EmitLayers.counter
#print axioms ProjectedCensusFV2EmitLayers.endRule
#print axioms ProjectedCensusFV2EmitLayers.layerTime
#print axioms ProjectedCensusFV2EmitLayers.bodyTime
