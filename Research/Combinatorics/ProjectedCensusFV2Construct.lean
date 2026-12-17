module
public import Research.Combinatorics.ProjectedCensusFV2Balanced
public import Research.Combinatorics.ProjectedCensusFV2Modular

@[expose] public section
namespace ProjectedCensusFV2Construct

open Polynomial Research.ProjectedCensus.BinaryLinear
open ProjectedCensusFV2Raw ProjectedCensusFV2Inverse ProjectedCensusFV2Matrix
open ProjectedCensusFV2Gauss ProjectedCensusFV2Balanced ProjectedCensusFV2Array
open ProjectedCensusFV2Modular ProjectedCensusFV2Hash

variable {F : Type} [Field F] {n : Nat}

def input (F : Type) [Field F] (x : Vec n) (i : Nat) : F :=
  if extend x i then 1 else 0

theorem input_spec (x : Vec n) : Represents (input F x) (binary F x) := by
  intro i
  by_cases hi : i < n
  · exact (by
      simp only [input, extend, hi, ↓reduceDIte]
      exact (read_poly (fun j => if x j then (1:F) else 0) ⟨i,hi⟩).symm)
  · simp [input,extend,hi,binary,poly,coeff_monomial,
      show ∀ j : Fin n, i ≠ j.val from fun j => by omega]

def four (m : Nat) (e : Nat → F) (t : F) (x : Vec n) (j : Fin 4) :=
  evaluate (scale m)
    (ProjectedCensusFV2Modular.iterate (scale m) e (input F x) (Nat.clog 2 m * j.val)) t

theorem four_spec {m : Nat} (hm : 1 < m) (hn : n ≤ m)
    {e : Nat → F} {E : F[X]} (he : Represents e E) (mon : E.Monic)
    (deg : E.natDegree = scale m) (t : F) (x : Vec n) :
    four m e t x = raw E (scale m) t (binary F x) := by
  have le := (scale_bounds m hm).1
  have small : (binary F x).natDegree < scale m := by
    apply lt_of_le_of_lt _ (show scale m - 1 < scale m by omega)
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (by omega)
  have ne : E ≠ 1 := by intro h; rw [h,natDegree_one] at deg; omega
  funext j
  have h := iterate_spec (by omega : 0 < scale m) mon deg he small (input_spec x)
    (Nat.clog 2 m * j.val)
  have lt := natDegree_modByMonic_lt (binary F x ^ (2^(Nat.clog 2 m * j.val))) mon ne
  have eq := evaluate_spec (s := scale m) (by omega) h t
  rw [pow_mul] at eq
  exact eq

variable [Fintype F] [DecidableEq F]

def construct (m : Nat) (ts : List F) (enc : (Fin 4 → F) → Vec (width m)) : Raw :=
  let e := relative ts (Nat.clog 2 m)
  ProjectedCensusFV2Matrix.compile ts fun _ t x => enc (four m e t x)

theorem construct_spec (two : (1 : F) + 1 = 0) (m : Nat) (hm : 1 < m)
    (q : Fintype.card F = count m) (ts : List F) (full : ∀ t, t ∈ ts) (nd : ts.Nodup)
    (enc : (Fin 4 → F) → Vec (width m)) (inj : Function.Injective enc)
    (enc_add : ∀ x y, enc (x + y) = plus (enc x) (enc y)) :
    Spread (construct m ts enc) m (width m) (scale m ^ 4) (scale m ^ 3) ∧
      ∀ n, (construct m ts enc n).length = count m := by
  let _ : CharP F 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    simpa only [Nat.cast_ofNat,one_add_one_eq_two] using two)
  obtain ⟨E,he,mon,ir,deg⟩ := relative_spec two ts full (Nat.clog 2 m)
  obtain ⟨spread,len⟩ := balanced m hm q E mon ir deg ts full nd enc inj enc_add
  constructor
  · intro n hn hp S big
    have eq : construct m ts enc n = polys m E ts enc n := by
      unfold construct polys ProjectedCensusFV2Matrix.compile
      simp only [four_spec hm hn he mon deg]
    rw [eq]
    exact spread n hn hp S big
  · intro n
    simpa only [construct,polys,compile_length] using len n

end ProjectedCensusFV2Construct

#print axioms ProjectedCensusFV2Construct.input
#print axioms ProjectedCensusFV2Construct.input_spec
#print axioms ProjectedCensusFV2Construct.four
#print axioms ProjectedCensusFV2Construct.four_spec
#print axioms ProjectedCensusFV2Construct.construct
#print axioms ProjectedCensusFV2Construct.construct_spec
