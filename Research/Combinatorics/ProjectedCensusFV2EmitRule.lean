module
public import Research.Combinatorics.ProjectedCensusFV2GenerateCNF

@[expose] public section
namespace ProjectedCensusFV2EmitRule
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

abbrev U (x : α → Word) (n : α → ℕ) := Poly x (fun i => encodeNat (n i))

variable {t j : α → ℕ}

theorem litPair (ht : U x t) (hj : U x j) :
    U x (fun i => ProjectedCensusFV2FactIndex.pair (t i) (j i)) :=
  plus _ _ (power _ (plus t j ht hj) 2) ht

theorem address (ht : U x t) (hj : U x j) (a : Symbol q k) :
    U x (fun i => index (t i) (j i) a) :=
  litPair (litPair ht hj) (j := fun _ => (alphabet q k).idxOf a) (constant _ _)

theorem small (x : α → Word) (n : ℕ) : U x (fun _ => n) := constant _ _

theorem add (ht : U x t) (n : ℕ) : U x (fun i => t i+n) := plus _ _ ht (small x n)

theorem prev (hj : U x j) : U x (fun i => j i-1) := by
  exact concat (ProjectedCensusFV2UnaryEq.diff j (fun _ => 1) hj (small x 1)) (constant _ [false])

theorem put {c : α → Clause} (ht : U x t) (hj : U x j) (a : Symbol q k) (b : Bool)
    (h : Poly x (fun i => encodeLits (c i))) :
    Poly x (fun i => encodeLits ((index (t i) (j i) a,b)::c i)) :=
  cons _ b c (address ht hj a) h

theorem last (ht : U x t) (hj : U x j) (a : Symbol q k) (b : Bool) :
    Poly x (fun i => encodeLits [(index (t i) (j i) a,b)]) :=
  put (c := fun _ => []) ht hj a b (constant _ [])

variable (M : Table q k)

theorem oneRule (ht : U x t) (hj : U x j) (a b : Bool) (u v w z : Symbol q k) :
    Generates x (fun i => rule M (t i) (j i) a b u v w z) := by
  unfold rule
  apply clause 5 (fun _ => rfl)
  apply put ht (small x 0)
  apply put ht (prev hj)
  apply put ht hj
  apply put ht (add hj 1)
  exact last (add ht 1) hj _ _

theorem groupTime (ht : U x t) (hj : U x j) (a b : Bool) :
    Generates x (fun i => group M (t i) (j i) a b) := by
  unfold group every
  apply family
  intro u
  apply family
  intro v
  apply family
  intro w
  apply family
  exact oneRule M ht hj a b u v w

end ProjectedCensusFV2EmitRule

#print axioms ProjectedCensusFV2EmitRule.litPair
#print axioms ProjectedCensusFV2EmitRule.address
#print axioms ProjectedCensusFV2EmitRule.small
#print axioms ProjectedCensusFV2EmitRule.add
#print axioms ProjectedCensusFV2EmitRule.prev
#print axioms ProjectedCensusFV2EmitRule.put
#print axioms ProjectedCensusFV2EmitRule.last
#print axioms ProjectedCensusFV2EmitRule.oneRule
#print axioms ProjectedCensusFV2EmitRule.groupTime
