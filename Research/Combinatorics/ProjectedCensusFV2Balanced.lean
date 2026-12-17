module
public import Research.Combinatorics.ProjectedCensusFV2Raw
public import Research.Combinatorics.ProjectedCensusFV2Matrix

@[expose] public section
namespace ProjectedCensusFV2Balanced

open Polynomial Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2Raw ProjectedCensusFV2Inverse ProjectedCensusFV2Matrix
open ProjectedCensusFV2Gauss

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]

noncomputable def polys (m : Nat) (E : F[X]) (ts : List F)
    (enc : (Fin 4 → F) → Vec (width m)) : Raw :=
  ProjectedCensusFV2Matrix.compile ts fun _ t x => enc (raw E (scale m) t (binary F x))

theorem balanced (m : Nat) (hm : 1 < m)
    (q : Fintype.card F = count m)
    (E : F[X]) (h : E.Monic) (irr : Irreducible E) (degree : E.natDegree = scale m)
    (ts : List F) (full : ∀ t, t ∈ ts) (nd : ts.Nodup)
    (enc : (Fin 4 → F) → Vec (width m)) (inj : Function.Injective enc)
    (enc_add : ∀ x y, enc (x + y) = plus (enc x) (enc y)) :
    Spread (polys m E ts enc) m (width m) (scale m ^ 4) (scale m ^ 3) ∧
      ∀ n, (polys m E ts enc n).length = count m := by
  have le := (scale_bounds m hm).1
  constructor
  · apply compile_labels ts full enc inj enc_add (fun _ t x => raw E (scale m) t (binary F x))
    · intro n t x y
      unfold plus
      rw [binary_add, scale, raw_add E h]
    · intro n hn _ S large
      exact binary_spread _ (by omega) q E h irr degree (hn.trans le) S large
  · intro n
    have eq : ts.toFinset = Finset.univ := by ext t; simp [full t]
    unfold polys
    rw [compile_length, ← List.toFinset_card_of_nodup nd, eq, Finset.card_univ, q]

open ProjectedCensusFV2Original ProjectedCensusFV2Masks

theorem polynomial_reconstruction (C : CircuitList) (cover : Covers C)
    (input : List Bool) (hm : 1 < budget input)
    (q : Fintype.card F = count (budget input))
    (E : F[X]) (h : E.Monic) (irr : Irreducible E) (degree : E.natDegree = scale (budget input))
    (ts : List F) (full : ∀ t, t ∈ ts) (nd : ts.Nodup)
    (enc : (Fin 4 → F) → Vec (width (budget input))) (inj : Function.Injective enc)
    (enc_add : ∀ x y, enc (x + y) = plus (enc x) (enc y)) :
    let m := budget input
    let R := polys m E ts enc
    let P := projections R m (width m) (scale m ^ 4) (scale m ^ 3)
      (balanced m hm q E h irr degree ts full nd enc inj enc_add).1
    let algorithm := reconstruct C input (width m) (scale m ^ 4) (scale m ^ 3)
      P (inverses R (width m))
    (∀ w, algorithm = some w → ValidWitness input w ∧ w.length ≤ input.length) ∧
      (algorithm = none ↔ ¬ SAT input) := by
  obtain ⟨hp,hd,hle,_⟩ := parameter_bounds _ hm
  exact raw_reconstruction C cover input _ _ _ _
    (balanced _ hm q E h irr degree ts full nd enc inj enc_add).1 hp hd hle

end ProjectedCensusFV2Balanced

#print axioms ProjectedCensusFV2Balanced.polys
#print axioms ProjectedCensusFV2Balanced.balanced
#print axioms ProjectedCensusFV2Balanced.polynomial_reconstruction
