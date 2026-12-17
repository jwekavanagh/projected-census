module
public import Research.Combinatorics.ProjectedCensusFV2WireCodec

@[expose] public section
namespace ProjectedCensusFV2WireBounds
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Masks
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Fallback

def countBound : Bound := b*(4*gates+1)+4*guardSize+1
def circuitBound : Bound := «variables»+(14*countBound+1)
def stageBound : Bound := input+gates
def wireSize : Bound := upper circuitBound

theorem degrees : (upper stageBound).deg = 14 ∧ countBound.deg = 17 ∧
    circuitBound.deg = 17 ∧ wireSize.deg = 18 := ⟨rfl,rfl,rfl,rfl⟩

theorem stage (m : ℕ) (s : Verifier) (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m) (d : ℕ)
    (hd : d ≤ s.n) : (encode s d).length ≤ (upper stageBound).val m :=
  wire_bound stageBound s d m (Nat.add_le_add hn hg) hd

theorem three_cost (N : ℕ) (cs : CNF) (h : boundedCNF N cs) :
    size (formula cs) ≤ 14*cs.length+1 := by
  induction cs with
  | nil => simp [formula,size]
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih (fun x hx => h x (by simp [hx]))
    have l := (clause_bound N c hc.2).2
    simp only [formula,andE,size,List.length_cons]
    omega

def compiled (cs : CNF) (d : ℕ) := verifier (extent cs d) cs (extent_spec cs d).2
def queryBits (cs : CNF) (d : ℕ) := encode (compiled cs d) d

theorem query_spec (m N d : ℕ) (cs : CNF) (bd : boundedCNF N cs) (hd : d ≤ N)
    (hn : N ≤ variables.val m) (hc : cs.length ≤ countBound.val m) :
    (queryBits cs d).length ≤ wireSize.val m := by
  have ext := extent_le cs d N hd bd
  have g : (compiled cs d).gs.length ≤ 14*cs.length+1 := by
    simp only [compiled,verifier,compile_length]
    exact three_cost N cs bd
  exact wire_bound circuitBound _ _ _ (Nat.add_le_add (ext.trans hn)
    (g.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 14 hc) 1))) (extent_spec cs d).1

theorem census_size (m d r : ℕ) (s : Verifier) (e : Expr)
    (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m)
    (hd : d ≤ bCap m*m) (hr : r ≤ bCap m)
    (he : bounded (d+r*(s.n+s.gs.length)) e) (hs : size e ≤ guardCap m) :
    (queryBits (censusQuery d r s.n s.o s.gs e) d).length ≤ wireSize.val m := by
  have base := circuit_cnf_bounded _ _ _ s.hw s.ho
  have hc := copy_cnf_bounded _ _ r d base
  have hb := attach_guard_bounded _ _ _ hc he
  apply query_spec m _ _ _ hb (by omega)
  · exact Nat.add_le_add (Nat.add_le_add hd (Nat.mul_le_mul hr (Nat.add_le_add hn hg))) hs
  · apply (census_query_clause_bound _ _ _ _ _ _).trans
    change _ ≤ bCap m*(4*gCap m+1)+4*guardCap m+1
    gcongr

theorem small (m r : ℕ) (s : Verifier) (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m)
    (hr : r ≤ bCap m) :
    (queryBits (smallQuery s.n s.o r s.gs) (r*s.n)).length ≤ wireSize.val m := by
  apply census_size m _ _ _ _ hn hg (Nat.mul_le_mul hr hn) hr
    (small_guard_bounded _ _ _ (by omega))
  apply (small_guard_size _ _ _).trans
  unfold guardCap
  exact Nat.add_le_add_left (Nat.mul_le_mul hr (by omega)) 1

theorem large (m r c : ℕ) (s : Verifier) (rows : List Row)
    (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m) (hr : r ≤ bCap m)
    (hp : rows.length ≤ m) (hc : c ≤ 2^rows.length)
    (hw : ∀ row ∈ rows, ∀ j ∈ row.wires, j < s.n)
    (hl : ∀ row ∈ rows, row.wires.length ≤ s.n) :
    (queryBits (largeQuery s.n s.o r c s.gs rows) (r*rows.length)).length ≤ wireSize.val m := by
  apply census_size m _ _ _ _ hn hg (Nat.mul_le_mul hr hp) hr
    (large_guard_bounded _ _ _ _ _ hc (by omega) hw)
  apply (large_guard_size _ _ _ _ _ hc hl).trans
  unfold guardCap
  have h := Nat.mul_le_mul hp (show 2*s.n+24 ≤ 2*m+24 by omega)
  exact Nat.add_le_add_left (Nat.mul_le_mul hr (by omega)) 1

open ProjectedCensusFV2Inverse ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded ProjectedCensusFV8B

theorem trace (E : Enumerator) (m : ℕ) (hm : 1 < m) (v : Verifier)
    (hn : v.n ≤ m) (hg : v.gs.length ≤ m) (j : ℕ) (hj : j ≤ m) :
    let s := reached E m hm v j
    (encode s s.n).length ≤ (upper stageBound).val m ∧
    (∀ r ≤ scale m ^ 4, (queryBits (smallQuery s.n s.o r s.gs) (r*s.n)).length ≤ wireSize.val m) ∧
    (width m < s.n → ∀ rows ∈ (dataFor m hm).family s.n, ∀ c ≤ 2^rows.length,
      (queryBits (largeQuery s.n s.o (scale m ^ 3) c s.gs rows)
        (scale m ^ 3*rows.length)).length ≤ wireSize.val m) := by
  intro s
  obtain ⟨ns,gs,_⟩ := trace_bound E m hm v hn hg j hj
  obtain ⟨le,ble⟩ := census_bounds m hm
  refine ⟨stage m s ns gs _ le_rfl,fun r hr => small m r s ns gs (hr.trans ble),?_⟩
  intro wide rows hr c hc
  have hw := (dataFor m hm).width s.n ns rows hr
  exact large m _ _ s rows ns gs (le.trans ble) (hw.le.trans (wide.le.trans ns))
    hc ((dataFor m hm).bounded _ ns _ hr) (row_size m hm _ _ hr)

end ProjectedCensusFV2WireBounds

#print axioms ProjectedCensusFV2WireBounds.countBound
#print axioms ProjectedCensusFV2WireBounds.circuitBound
#print axioms ProjectedCensusFV2WireBounds.stageBound
#print axioms ProjectedCensusFV2WireBounds.wireSize
#print axioms ProjectedCensusFV2WireBounds.degrees
#print axioms ProjectedCensusFV2WireBounds.stage
#print axioms ProjectedCensusFV2WireBounds.three_cost
#print axioms ProjectedCensusFV2WireBounds.compiled
#print axioms ProjectedCensusFV2WireBounds.queryBits
#print axioms ProjectedCensusFV2WireBounds.query_spec
#print axioms ProjectedCensusFV2WireBounds.census_size
#print axioms ProjectedCensusFV2WireBounds.small
#print axioms ProjectedCensusFV2WireBounds.large
#print axioms ProjectedCensusFV2WireBounds.trace
