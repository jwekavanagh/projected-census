module
public import Research.Combinatorics.ProjectedCensusFV2Neighborhood

@[expose] public section
namespace ProjectedCensusFV2FactIndex
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer
variable {q k : ℕ}
open ProjectedCensusFV2Neighborhood
open ProjectedCensusFV8D (Lit Clause CNF clauseSat cnfSat cnf_append encodeCNF encodeLits encodeClauses)
open ProjectedCensusFV8C (encodeNat)

def cells : List Cell := [none,some false,some true]

def vectors : (n : ℕ) → List (Fin n → Cell)
  | 0 => [Fin.elim0]
  | n+1 => cells.flatMap fun c => (vectors n).map (Fin.cons c)

theorem cells_all (c : Cell) : c ∈ cells := by
  match c with
  | none | some false | some true => simp [cells]

theorem vectors_all (n : ℕ) (f : Fin n → Cell) : f ∈ vectors n := by
  induction n with
  | zero =>
    exact List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [vectors]
    refine List.mem_flatMap.mpr ⟨f 0,cells_all _,List.mem_map.mpr
      ⟨fun i => f i.succ,ih _,?_⟩⟩
    funext i
    cases i using Fin.cases <;> simp

def alphabet (q k : ℕ) : List (Symbol q k) :=
  (List.finRange (q+1)).flatMap fun l => cells.flatMap fun c =>
    (vectors (k+1)).map fun f => (l,c,f)

theorem complete (a : Symbol q k) : a ∈ alphabet q k :=
  List.mem_flatMap.mpr ⟨a.1,List.mem_finRange _,List.mem_flatMap.mpr
    ⟨a.2.1,cells_all _,List.mem_map.mpr ⟨a.2.2,vectors_all _ _,rfl⟩⟩⟩

def pair (a b : ℕ) := (a+b)^2+a

theorem pair_inj {a b c d : ℕ} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have mono (x y z w : ℕ) (lt : x+y < z+w) : pair x y < pair z w := by
    have u := Nat.pow_le_pow_left lt 2
    rw [show (x+y+1)^2 = (x+y)^2+2*(x+y)+1 by ring] at u
    unfold pair
    omega
  have e : a+b = c+d := by
    rcases lt_trichotomy (a+b) (c+d) with l|l|l
    · exact ((mono _ _ _ _ l).ne h).elim
    · exact l
    · exact ((mono _ _ _ _ l).ne h.symm).elim
  unfold pair at h
  rw [e] at h
  omega

def index (t j : ℕ) (a : Symbol q k) := pair (pair t j) ((alphabet q k).idxOf a)

theorem inj {t j u i : ℕ} {a b : Symbol q k} (e : index t j a = index u i b) :
    t = u ∧ j = i ∧ a = b := by
  obtain ⟨h,g⟩ := pair_inj e
  obtain ⟨h₁,h₂⟩ := pair_inj h
  have r := List.getElem?_idxOf (complete a)
  rw [g,List.getElem?_idxOf (complete b)] at r
  exact ⟨h₁,h₂,(Option.some.inj r).symm⟩

end ProjectedCensusFV2FactIndex

#print axioms ProjectedCensusFV2FactIndex.cells
#print axioms ProjectedCensusFV2FactIndex.vectors
#print axioms ProjectedCensusFV2FactIndex.cells_all
#print axioms ProjectedCensusFV2FactIndex.vectors_all
#print axioms ProjectedCensusFV2FactIndex.alphabet
#print axioms ProjectedCensusFV2FactIndex.complete
#print axioms ProjectedCensusFV2FactIndex.pair
#print axioms ProjectedCensusFV2FactIndex.pair_inj
#print axioms ProjectedCensusFV2FactIndex.index
#print axioms ProjectedCensusFV2FactIndex.inj
