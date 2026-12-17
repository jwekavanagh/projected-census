module
public import Research.Combinatorics.ProjectedCensusFV2Comparator

/-! Explicit CNF syntax, SAT and projected feasibility for Section 2. -/
@[expose] public section
namespace ProjectedCensusFV2Masks
open ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G

def feasible (s : Verifier) (d : ℕ) (z : List Bool) : Prop :=
  ∃ w, Accept s.n s.o s.gs w ∧ w.take d = z

def parseLits : ℕ → List Bool → Option (Clause × List Bool)
  | 0, s => some ([],s)
  | n+1, s => do
    let (x,b::rest) ← parseNat s | none
    let (ls,t) ← parseLits n rest
    return ((x,b)::ls,t)

def parseClauses : ℕ → List Bool → Option (CNF × List Bool)
  | 0, s => some ([],s)
  | n+1, s => do
    let (m,r) ← parseNat s
    let (c,u) ← parseLits m r
    let (cs,v) ← parseClauses n u
    return (c::cs,v)

def parseFormula (s : List Bool) : Option (ℕ × CNF) := do
  let (n,r) ← parseNat s
  let (m,t) ← parseNat r
  let (cs,[]) ← parseClauses m t | none
  return (n,cs)

theorem lits_roundtrip (c : Clause) (t : List Bool) :
    parseLits c.length (encodeLits c ++ t) = some (c,t) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    rcases l with ⟨x,b⟩
    simp [parseLits,encodeLits,List.append_assoc,nat_roundtrip,ih]

theorem clauses_roundtrip (cs : CNF) (t : List Bool) :
    parseClauses cs.length (encodeClauses cs ++ t) = some (cs,t) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    simp [parseClauses,encodeClauses,List.append_assoc,nat_roundtrip,lits_roundtrip,ih]

theorem formula_roundtrip (n : ℕ) (cs : CNF) :
    parseFormula (encodeCNF n cs) = some (n,cs) := by
  have h := clauses_roundtrip cs []
  rw [List.append_nil] at h
  simp [parseFormula,encodeCNF,List.append_assoc,nat_roundtrip,h]

def indexed (n : ℕ) (cs : CNF) : Prop :=
  ∀ c ∈ cs, ∀ l ∈ c, l.1 < n

instance (n : ℕ) (cs : CNF) : Decidable (indexed n cs) := by
  unfold indexed
  infer_instance

def SAT (s : List Bool) : Prop :=
  ∃ n cs, parseFormula s = some (n,cs) ∧ encodeCNF n cs = s ∧
    indexed n cs ∧ ∃ r, cnfSat r cs

end ProjectedCensusFV2Masks

#print axioms ProjectedCensusFV2Masks.lits_roundtrip
#print axioms ProjectedCensusFV2Masks.clauses_roundtrip
#print axioms ProjectedCensusFV2Masks.formula_roundtrip
