module
public import Research.Combinatorics.ProjectedCensusFV2Bridge

@[expose] public section
namespace ProjectedCensusFV2Fallback
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Inverse
open ProjectedCensusFV2Uniform ProjectedCensusFV2Bounded

def cnfSize (cs : CNF) (d : ℕ) := (encodeCNF (extent cs d) cs).length+d+1

theorem extent_le (cs : CNF) (d n : ℕ) (hd : d ≤ n) (h : boundedCNF n cs) :
    extent cs d ≤ n := by
  have aux (xs : List ℕ) (hx : ∀ i ∈ xs, i ≤ n) : xs.foldr max d ≤ n := by
    induction xs with
    | nil => exact hd
    | cons a xs ih =>
      exact max_le (hx _ (by simp)) (ih (fun x hx' => hx x (by simp [hx'])))
  apply aux
  intro i hi
  obtain ⟨c,hc,hi⟩ := List.mem_flatMap.mp hi
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hi
  exact (h c hc).2 l hl

theorem actual_size (m d n : ℕ) (cs : CNF) (hd : d ≤ n) (h : boundedCNF n cs)
    (hs : (encodeCNF n cs).length ≤ globalEnvelope m) (hp : d ≤ bCap m*m) :
    cnfSize cs d ≤ interfaceSize.val m := by
  change cnfSize cs d ≤ globalEnvelope m + bCap m*m + 1
  apply Nat.add_le_add_right
  apply Nat.add_le_add _ hp
  have le := extent_le cs d n hd h
  apply le_trans _ hs
  simp only [encodeCNF,encodeNat,List.length_append,List.length_replicate]
  omega

theorem cutoff_size (m D c : ℕ) (s : Verifier) (rows : List Row)
    (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m) (hd : D ≤ bCap m)
    (hp : rows.length ≤ m) (hc : c ≤ 2^rows.length)
    (hr : ∀ r ∈ rows, ∀ j ∈ r.wires, j < s.n)
    (hs : ∀ r ∈ rows, r.wires.length ≤ s.n) :
    cnfSize (largeQuery s.n s.o D c s.gs rows) (D*rows.length) ≤ interfaceSize.val m := by
  have he := large_guard_bounded D (s.n+s.gs.length) c s.n rows hc (by omega) hr
  have hb := attach_guard_bounded _ _ _ (copy_cnf_bounded _ _ D (D*rows.length)
    (circuit_cnf_bounded _ _ _ s.hw s.ho)) he
  exact actual_size _ _ _ _ (by omega) hb
    (global_large_query_bound m D c s rows hn hg hd hp hc hr hs) (Nat.mul_le_mul hd hp)

def ReplyBound (E : Enumerator) (a A : ℕ) :=
  ∀ cs d, (E cs d).length ≤ clock a A (cnfSize cs d)

theorem record_limit (E : Enumerator) (a A : ℕ) (ha : 1 ≤ a) (cost : ReplyBound E a A)
    (m D : ℕ) (s : Verifier) (rows : List Row)
    (hn : s.n ≤ m) (hg : s.gs.length ≤ gCap m) (hd : D ≤ bCap m)
    (hp : rows.length ≤ m) (hk : 2^rows.length ≤ kCap m)
    (hr : ∀ r ∈ rows, ∀ j ∈ r.wires, j < s.n)
    (hs : ∀ r ∈ rows, r.wires.length ≤ s.n) :
    Nat.log 2 (recordsFor E s.n s.o D s.gs rows).length + 1 ≤
      recordExponent a A * bits m^a + 1 := by
  rw [← Nat.log2_eq_log_two]
  unfold recordsFor
  apply record_budget a A m _ ha hk
  intro i hi
  refine ⟨_,cutoff_size m D (i+1) s rows hn hg hd hp hi hr hs,?_⟩
  simp only [extractRecords,retainRecords,List.length_map]
  exact (List.length_filter_le _ _).trans ((List.length_filterMap_le _ _).trans (cost _ _))

theorem small_size (m b : ℕ) (s : Verifier) (hn : s.n ≤ m)
    (hg : s.gs.length ≤ gCap m) (hb : b ≤ bCap m) :
    cnfSize (smallQuery s.n s.o b s.gs) (b*s.n) ≤ interfaceSize.val m := by
  have he := small_guard_bounded b s.n (s.n+s.gs.length) (by omega)
  have h := attach_guard_bounded _ _ _ (copy_cnf_bounded _ _ b (b*s.n)
    (circuit_cnf_bounded _ _ _ s.hw s.ho)) he
  exact actual_size _ _ _ _ (by omega) h
    (global_small_query_bound m b s hn hg hb) (Nat.mul_le_mul hb hn)

def dataFor (m : ℕ) (hm : 1 < m) :=
  projections (tables m) m _ _ _ (tables_spec m hm).1

theorem family_bound (m : ℕ) (hm : 1 < m) (n : ℕ) :
    ((dataFor m hm).family n).length ≤ count m := by
  change (family (tables m) (width m) n).length ≤ _
  simp only [family,List.length_map,matrices]
  split
  · rw [List.length_map,(tables_spec m hm).2]
  · exact Nat.zero_le _

theorem row_size (m : ℕ) (hm : 1 < m) (n : ℕ) (rows : List Row)
    (hr : rows ∈ (dataFor m hm).family n) :
    ∀ r ∈ rows, r.wires.length ≤ n := by
  change rows ∈ family (tables m) (width m) n at hr
  obtain ⟨M,_,rfl⟩ := List.mem_map.mp hr
  intro r h
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  exact (affine_bound 0 [] _ n).1

theorem census_bounds (m : ℕ) (hm : 1 < m) :
    scale m ^ 3 ≤ scale m ^ 4 ∧ scale m ^ 4 ≤ bCap m := by
  obtain ⟨lo,hi⟩ := scale_bounds m hm
  refine ⟨Nat.pow_le_pow_right (by omega) (by decide),?_⟩
  apply le_trans (Nat.pow_le_pow_left (by omega : scale m ≤ 2*(m+2)) 4)
  rw [mul_pow]
  exact le_rfl

theorem fits (E : Enumerator) (a A : ℕ) (ha : 1 ≤ a) (cost : ReplyBound E a A) :
    ∃ N, ∀ m ≥ N, ∀ hm : 1 < m, ∀ s : Verifier, s.n ≤ m → s.gs.length ≤ gCap m →
      width m < s.n →
      (selectedPairs E s.n s.o (scale m ^ 3) s.gs ((dataFor m hm).family s.n)).length ≤
        2^(width m-1) := by
  obtain ⟨N,hN⟩ := eventual_guard a A
  refine ⟨N,?_⟩
  intro m big hm s hn hg wide
  obtain ⟨hp,_,hd,_,hk⟩ := parameter_bounds m hm
  have lo := (scale_bounds m hm).1
  apply bounded_selected_pairs_fit E _ _ _ _ (dataFor m hm) s hn hp (by omega) hd
    (family_bound m hm s.n) (hN m big _ lo)
  intro rows hr
  have hw := (dataFor m hm).width s.n hn rows hr
  obtain ⟨h₁,h₂⟩ := census_bounds m hm
  exact record_limit E a A ha cost m _ s rows hn hg (h₁.trans h₂)
    (by omega) (by rwa [hw]) ((dataFor m hm).bounded _ hn _ hr) (row_size m hm _ _ hr)

def reached (E : Enumerator) (m : ℕ) (hm : 1 < m) (v : Verifier) (j : ℕ) :=
  traceState (boundedStep E _ _ _ (dataFor m hm) (inverses (tables m) (width m))) v j

theorem trace_bound (E : Enumerator) (m : ℕ) (hm : 1 < m) (v : Verifier)
    (hn : v.n ≤ m) (hg : v.gs.length ≤ m) (j : ℕ) (hj : j ≤ m) :
    let s := reached E m hm v j
    s.n ≤ m ∧ s.gs.length ≤ gCap m ∧
    (∀ b ≤ scale m ^ 4, cnfSize (smallQuery s.n s.o b s.gs) (b*s.n) ≤ interfaceSize.val m) ∧
    (width m < s.n → ∀ rows ∈ (dataFor m hm).family s.n, ∀ c ≤ 2^rows.length,
      cnfSize (largeQuery s.n s.o (scale m ^ 3) c s.gs rows)
        (scale m ^ 3*rows.length) ≤ interfaceSize.val m) ∧
    (m+1)*(schedule (scale m ^ 4) (2^width m) ((dataFor m hm).family s.n).length).length
      ≤ calls.val m := by
  intro s
  obtain ⟨_,_,_,qle,kle⟩ := parameter_bounds m hm
  obtain ⟨le,ble⟩ := census_bounds m hm
  have q (n : ℕ) (_ : n ≤ m) := (family_bound m hm n).trans qle
  obtain ⟨ns,gs⟩ := bounded_trace_resource E _ _ _ (dataFor m hm)
    (inverses (tables m) (width m)) v hn hg q kle j hj
  refine ⟨ns,gs,fun b hb => small_size m b s ns gs (hb.trans ble),?_,
    global_call_bound m _ _ _ _ ble kle (q _ ns) le_rfl⟩
  intro wide rows hr c hc
  have hw := (dataFor m hm).width s.n ns rows hr
  exact cutoff_size m _ _ s rows ns gs (le.trans ble) (hw.le.trans (wide.le.trans ns))
    hc ((dataFor m hm).bounded _ ns _ hr) (row_size m hm _ _ hr)

theorem eventual_no_fallback (E : CircuitList) (a A : ℕ) (ha : 1 ≤ a)
    (cost : ReplyBound (toCNF E) a A) :
    ∃ N, ∀ x : List Bool, N ≤ x.length → ∀ v, checked x = some v →
      ∀ hm : 1 < budget x, ∀ j ≤ v.n,
      let m := budget x
      let s := reached (toCNF E) m hm v j
      width m < s.n →
      (selectedPairs (toCNF E) s.n s.o (scale m ^ 3) s.gs
        ((dataFor m hm).family s.n)).length ≤ 2^(width m-1) := by
  obtain ⟨N,h⟩ := fits _ _ _ ha cost
  refine ⟨N,?_⟩
  intro x big v hv hm j hj m s
  obtain ⟨hn,hg,_⟩ := checked_sound x v hv
  have le : x.length ≤ budget x := by unfold budget; omega
  have tr := trace_bound (toCNF E) m hm v (hn.trans le) hg j (hj.trans (hn.trans le))
  exact h m (big.trans le) hm s tr.1 tr.2.1

end ProjectedCensusFV2Fallback

#print axioms ProjectedCensusFV2Fallback.cnfSize
#print axioms ProjectedCensusFV2Fallback.extent_le
#print axioms ProjectedCensusFV2Fallback.actual_size
#print axioms ProjectedCensusFV2Fallback.cutoff_size
#print axioms ProjectedCensusFV2Fallback.ReplyBound
#print axioms ProjectedCensusFV2Fallback.record_limit
#print axioms ProjectedCensusFV2Fallback.small_size
#print axioms ProjectedCensusFV2Fallback.dataFor
#print axioms ProjectedCensusFV2Fallback.family_bound
#print axioms ProjectedCensusFV2Fallback.row_size
#print axioms ProjectedCensusFV2Fallback.census_bounds
#print axioms ProjectedCensusFV2Fallback.fits
#print axioms ProjectedCensusFV2Fallback.reached
#print axioms ProjectedCensusFV2Fallback.trace_bound
#print axioms ProjectedCensusFV2Fallback.eventual_no_fallback
