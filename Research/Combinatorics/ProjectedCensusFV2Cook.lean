module
public import Research.Combinatorics.ProjectedCensusFV2EmitTableau

public import Research.Combinatorics.ProjectedCensusFV2SATinNP
@[expose] public section
namespace ProjectedCensusFV2Cook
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

open ProjectedCensusFV2Time
open ProjectedCensusFV2Envelope (entry)
open ProjectedCensusFV2Masks (SAT)
open ProjectedCensusFV2CanonicalCNF (instanceOf accepts)

def witnessBound (d : ℕ) (z : Word) := (z.length+2)^d
def horizon (d B e : ℕ) (z : Word) := B*((entry z).length+witnessBound d z+2)^e

def reduce (M : Table q k) (d B e : ℕ) (z : Word) :=
  instanceOf M (entry z) (witnessBound d z) (horizon d B e z)

theorem time (M : Table q k) (d B e : ℕ) : Time 1 (reduce M d B e) := by
  have src : Poly id entry := ProjectedCensusFV2PairPoly.escape id
  have w : U id (witnessBound d) :=
    power _ (add (t := fun z : Word => z.length) (ProjectedCensusFV2UnaryMath.length id) 2) d
  have l : U id (fun z => (entry z).length) :=
    thenRun src (ProjectedCensusFV2UnaryMath.length entry)
  have sum : U id (fun z => (entry z).length+witnessBound d z) := plus _ _ l w
  have t : U id (horizon d B e) := mul _ _ (small id B) (power _ (add sum 2) e)
  exact (total _).mp (ProjectedCensusFV2EmitTableau.machineTime M entry src w t)

theorem serialized (M : Table q k) (d B e : ℕ) :
    ∃ C r : ℕ, ∀ z : Word, (reduce M d B e z).length ≤ C*(z.length+2)^r := by
  obtain ⟨C,r,a,b,N,h⟩ := (polynomial _).mp (time M d B e)
  refine ⟨C,r,fun z => ?_⟩
  rw [← (h z).2]
  exact ProjectedCensusFV2Composition.length _ _ _

theorem certificate (M : Table q k) (d B e : ℕ) (V : FunctionOnBits)
    (h : ∀ z : Word, Halted M (B*(z.length+2)^e) z ∧ result M (B*(z.length+2)^e) z = V z)
    (x : Word) :
    SAT (reduce M d B e x) ↔
      ∃ y : Word, y.length ≤ (x.length+2)^d ∧ V (entry x ++ y) = [true] := by
  rw [reduce,accepts]
  apply exists_congr
  intro y
  apply and_congr_right
  intro hy
  have le : B*((entry x ++ y).length+2)^e ≤ horizon d B e x := by
    rw [List.length_append]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_left hy _) _) _)
  rw [(stable M _ _ _ (h _).1 le).2,(h _).2]

theorem hardness (L : Language) (h : NP L) : Reduces L SAT := by
  obtain ⟨d,V,t,v⟩ := h
  obtain ⟨B,e,q,k,M,hM⟩ := (polynomial V).mp t
  exact ⟨reduce M d B e,time M d B e,fun x =>
    (v x).trans (certificate M d B e V hM x).symm⟩

theorem complete : NP SAT ∧ ∀ L, NP L → Reduces L SAT :=
  ⟨ProjectedCensusFV2SATinNP.membership,hardness⟩

theorem collapse : P SAT ↔ P = NP :=
  ⟨ProjectedCensusFV2Inclusion.collapse SAT hardness,ProjectedCensusFV2SATinNP.decision⟩

theorem quasi (a : ℕ) (ha : 1 ≤ a) (h : DTime a SAT) :
    ∀ L, NP L → DTime a L :=
  fun L hl => transfer a ha L SAT (hardness L hl) h

end ProjectedCensusFV2Cook

#print axioms ProjectedCensusFV2Cook.witnessBound
#print axioms ProjectedCensusFV2Cook.horizon
#print axioms ProjectedCensusFV2Cook.reduce
#print axioms ProjectedCensusFV2Cook.time
#print axioms ProjectedCensusFV2Cook.serialized
#print axioms ProjectedCensusFV2Cook.certificate
#print axioms ProjectedCensusFV2Cook.hardness
#print axioms ProjectedCensusFV2Cook.complete
#print axioms ProjectedCensusFV2Cook.collapse
#print axioms ProjectedCensusFV2Cook.quasi
