module
public import Research.Combinatorics.ProjectedCensusFV8G

/-! Candidate explicit parity-SAT query adapter for Section 5, using the
existing CNF compiler. This proves semantics of a query and bounds its
serialized length, not the threshold/exact-arity scheduling or clock. -/
@[expose] public section
namespace ProjectedCensusFV2Comparator
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G

theorem guard_sat (n : Nat) (F : CNF) (e : Expr)
    (hb : boundedCNF n F) (he : bounded n e) :
    (∃ r : Nat → Bool, cnfSat r (attachGuard n F e)) ↔
      ∃ r : Nat → Bool, cnfSat r F ∧ eval r e=true := by
  constructor
  · rintro ⟨r,hr⟩
    let w := baseList n r
    have hl : w.length=n := base_list_length n r
    have ha : agrees r w := base_list_agrees n r
    have hb' : boundedCNF w.length F := by rw [hl]; exact hb
    have he' : bounded w.length e := by rw [hl]; exact he
    obtain ⟨hf,hg⟩ := (attach_guard_projected w F e hb' he').mp ⟨r,ha,by rw [hl]; exact hr⟩
    exact ⟨readWire w,hf,hg⟩
  · rintro ⟨r,hf,hg⟩
    let w := baseList n r
    have hl : w.length=n := base_list_length n r
    have ha : agrees r w := base_list_agrees n r
    have hb' : boundedCNF w.length F := by rw [hl]; exact hb
    have he' : bounded w.length e := by rw [hl]; exact he
    have hf' := (cnf_agrees r w F ha hb').mp hf
    have hg' := (eval_congr e w.length r (readWire w) he' ha).symm.trans hg
    obtain ⟨t,_,ht⟩ := (attach_guard_projected w F e hb' he').mpr ⟨hf',hg'⟩
    exact ⟨t,by rw [hl] at ht; exact ht⟩

def hashQuery (s : Verifier) (row : Row) : CNF :=
  attachGuard (s.n+s.gs.length) (circuitCNF s.n s.o s.gs) (rowExpr row)

theorem row_bounded (n : Nat) (row : Row) (hr : ∀ j ∈ row.wires, j<n) :
    bounded n (rowExpr row) :=
  ⟨trivial,parity_bounded n row.wires hr⟩

theorem hash_query_correct (s : Verifier) (row : Row) (hr : ∀ j ∈ row.wires, j<s.n) :
    (∃ r : Nat → Bool, cnfSat r (hashQuery s row)) ↔
      ∃ w : List Bool, Accept s.n s.o s.gs w ∧ rowValue (readWire w) row=true := by
  unfold hashQuery
  rw [guard_sat _ _ _ (circuit_cnf_bounded _ _ _ s.hw s.ho) (row_bounded _ _ (fun j hj => by have h := hr j hj; omega))]
  constructor
  · rintro ⟨r,hF,hR⟩
    let w := bitsAt r 0 s.n
    have hA : Accept s.n s.o s.gs w := local_accept _ _ _ _ s.hw s.ho hF
    have hrow : rowValue (readWire w) row = rowValue r row := by
      apply row_congr s.n row _ _ hr
      intro j hj
      simpa [w] using bits_read r 0 s.n j hj
    exact ⟨w,hA,hrow.trans ((row_eval r row).symm.trans hR)⟩
  · rintro ⟨w,⟨hl,hA⟩,hR⟩
    have hw : wellFormed w.length s.gs := by rw [hl]; exact s.hw
    have ho : s.o < w.length+s.gs.length := by rw [hl]; exact s.ho
    obtain ⟨r,ha,hF⟩ := (circuit_cnf_projected w s.gs s.o hw ho).mpr hA
    have hrow : rowValue r row = rowValue (readWire w) row :=
      row_congr s.n row r (readWire w) hr (fun j hj => ha j (by rw [hl]; exact hj))
    rw [hl] at hF
    exact ⟨r,hF,(row_eval r row).trans (hrow.trans hR)⟩

def encodedHashQuery (s : Verifier) (row : Row) : List Bool :=
  encodeCNF (s.n+s.gs.length+size (rowExpr row)) (hashQuery s row)

-- Concrete polynomial envelope independent of hash alphabet and comparator
-- exponent. This is the repository's existing unary CNF encoding.
theorem hash_query_size (s : Verifier) (row : Row) (hr : ∀ j ∈ row.wires, j<s.n)
    (hs : row.wires.length ≤ s.n) :
    (encodedHashQuery s row).length ≤
      let N := s.n+s.gs.length+2*s.n+3
      N+2+(4*s.gs.length+1+4*(2*s.n+3)+1)*(5+3*(N+2)) := by
  dsimp only
  have hb := attach_guard_bounded (s.n+s.gs.length) (circuitCNF s.n s.o s.gs) (rowExpr row)
    (circuit_cnf_bounded _ _ _ s.hw s.ho) (row_bounded _ _ (fun j hj => by have h := hr j hj; omega))
  have h0 := cnf_encoding_bound _ _ hb
  have h1 := attach_guard_size (s.n+s.gs.length) (circuitCNF s.n s.o s.gs) (rowExpr row)
  have h2 := circuit_clause_bound s.n s.o s.gs
  have h3 : size (rowExpr row) ≤ 2*s.n+3 := by rw [row_size]; omega
  have hN : s.n+s.gs.length+size (rowExpr row) ≤ s.n+s.gs.length+2*s.n+3 := by omega
  have hQ : (hashQuery s row).length ≤ 4*s.gs.length+1+4*(2*s.n+3)+1 := by
    change (attachGuard _ _ _).length ≤ _
    omega
  change (encodeCNF _ _).length ≤ _
  apply le_trans h0
  exact Nat.add_le_add (by omega) (Nat.mul_le_mul hQ (by omega))

end ProjectedCensusFV2Comparator
#print axioms ProjectedCensusFV2Comparator.guard_sat
#print axioms ProjectedCensusFV2Comparator.row_bounded
#print axioms ProjectedCensusFV2Comparator.hash_query_correct
#print axioms ProjectedCensusFV2Comparator.hash_query_size
