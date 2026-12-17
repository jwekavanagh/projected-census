module
public import Research.Combinatorics.ProjectedCensusFV2B
public import Research.Combinatorics.ProjectedCensusFV2C
public import Research.Combinatorics.ProjectedCensusFV2Resources

/-! Stage 2A: bounded projection interface for an original input length m.
This module does not construct the algebraic projection family or inverses.
It restricts the old transition proofs to reachable dimensions, and retains
exactly the same executable census and witness-search branches. -/
@[expose] public section
namespace ProjectedCensusFV2Bounded
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2C

structure BoundedProjectionData (m p B D : Nat) where
  family : Nat → List (List Row)
  width : ∀ n ≤ m, ∀ rows ∈ family n, rows.length=p
  bounded : ∀ n ≤ m, ∀ rows ∈ family n, ∀ row ∈ rows, ∀ j ∈ row.wires, j < n
  balanced : ∀ s : Verifier, s.n ≤ m → p < s.n → B < (acceptedSet s.n s.o s.gs).card →
    ∃ rows ∈ family s.n, D ≤ (occupied (acceptedSet s.n s.o s.gs) (projValue s.n rows)).card

def restrictProjection (m p B D : Nat) (P : ProjectionData p B D) : BoundedProjectionData m p B D where
  family := P.family
  width := fun n _ => P.width n
  bounded := fun n _ => P.bounded n
  balanced := fun s _ => P.balanced s

def boundedProjectionDataOf (m p B D : Nat) (family : Nat → List (List Row))
    (width : ∀ n ≤ m, ∀ rows ∈ family n, rows.length=p)
    (bounded : ∀ n ≤ m, ∀ rows ∈ family n, ∀ row ∈ rows, ∀ i ∈ row.wires, i<n)
    (balanced : ∀ n ≤ m, p<n → ∀ S : Finset Nat, S ⊆ Finset.range (2^n) → B≤S.card →
      ∃ rows ∈ family n, D≤(S.image (projValue n rows)).card) : BoundedProjectionData m p B D where
  family := family
  width := width
  bounded := bounded
  balanced := by
    intro s hm hs hB
    apply balanced s.n hm hs (acceptedSet s.n s.o s.gs) _ (by omega)
    intro x hx
    exact (Finset.mem_filter.mp hx).1

def boundedStep {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D) (I : InverseData p P.family) (s : Verifier) : Sum Bool Verifier :=
  if hn : p < s.n then
    match smallScan E s.n s.o B s.gs with
    | some _ => .inl true
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      if ps.length=0 then .inl false
      else if ps.length ≤ 2^(p-1) then .inr (shorten p I s ps hn)
      else .inl (brute s)
  else .inl (brute s)

theorem bounded_step_hit {m : Nat} (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat) (P : BoundedProjectionData m p B D) (s : Verifier) (hm : s.n ≤ m)
    (hn : p < s.n) (hD : 0 < D) (hd : D ≤ 2^p) (hsmall : smallScan E s.n s.o B s.gs=none) (hs : VSat s) :
    ∃ w, Accept s.n s.o s.gs w ∧ ∃ rs, (rs,projValue s.n rs (msbValue w)) ∈ selectedPairs E s.n s.o D s.gs (P.family s.n) := by
  obtain ⟨x,hx,rs,hmem⟩ := large_branch_hit E hE s.n s.o B D p s.gs (P.family s.n) s.hw s.ho
    (P.width s.n hm) (P.bounded s.n hm) hD hd (P.balanced s hm hn) hsmall ((accepted_nonempty s).mpr hs)
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
  let w := word s.n x
  have hv : msbValue w=x := word_value _ _ hr
  have ha : Accept s.n s.o s.gs w := (accepted_mem _ _ _ _ (word_length _ _)).mp (hv.symm ▸ hx)
  exact ⟨w,ha,rs,hv.symm ▸ hmem⟩

theorem bounded_step_terminal {m : Nat} (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat) (P : BoundedProjectionData m p B D) (I : InverseData p P.family)
    (hD : 0 < D) (hd : D ≤ 2^p) (s : Verifier) (hm : s.n ≤ m) (a : Bool) (h : boundedStep E p B D P I s=.inl a) : a=true ↔ VSat s := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w =>
      have he : true=a := by simpa [boundedStep,hn,hs] using h
      subst a
      exact ⟨fun _ => ⟨w,small_scan_sound _ _ _ _ _ _ hs⟩,fun _ => rfl⟩
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      by_cases hz : ps.length=0
      · have he : false=a := by simpa [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] using h
        subst a
        constructor
        · intro hf; contradiction
        · intro ha
          obtain ⟨w,hw,rs,hmem⟩ := bounded_step_hit E hE p B D P s hm hn hD hd hs ha
          have hpos : 0 < ps.length := List.length_pos_of_mem hmem
          omega
      · by_cases hc : ps.length ≤ 2^(p-1)
        · simp [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
        · have he : brute s=a := by simpa [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          rw [← he]; exact brute_correct s
  · have he : brute s=a := by simpa [boundedStep,hn] using h
    rw [← he]; exact brute_correct s

theorem bounded_step_continue {m : Nat} (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat) (P : BoundedProjectionData m p B D) (I : InverseData p P.family)
    (hp : 0 < p) (hD : 0 < D) (hd : D ≤ 2^p) (s t : Verifier) (hm : s.n ≤ m) (h : boundedStep E p B D P I s=.inr t) :
    (VSat t ↔ VSat s) ∧ t.n < s.n := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [boundedStep,hn,hs] at h
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      by_cases hz : ps.length=0
      · simp [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] at h
      · by_cases hc : ps.length ≤ 2^(p-1)
        · have he : shorten p I s ps hn=t := by simpa [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          subst t
          refine ⟨⟨shorten_sound p I s ps hn,?_⟩,?_⟩
          · intro hsat
            obtain ⟨w,hw,rs,hmem⟩ := bounded_step_hit E hE p B D P s hm hn hD hd hs hsat
            have hf : ∀ pair ∈ ps, pair.1 ∈ P.family s.n := by
              intro pair hpair
              change pair ∈ (P.family s.n).flatMap (pairsFor E s.n s.o D s.gs) at hpair
              obtain ⟨rows,hrows,hm'⟩ := List.mem_flatMap.mp hpair
              unfold pairsFor at hm'
              obtain ⟨y,hy,he'⟩ := List.mem_map.mp hm'
              rw [← he']
              exact hrows
            exact shorten_complete p I s ps hn hp hc hf w hw rs hmem
          · change s.n-1 < s.n; omega
        · simp [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
  · simp [boundedStep,hn] at h

def boundedWitnessStep {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D)
    (I : InverseData p P.family) (s : Verifier) : SearchStep :=
  if hn : p < s.n then
    match smallScan E s.n s.o B s.gs with
    | some w => .inl (some w)
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      if ps.length=0 then .inl none
      else if ps.length ≤ 2^(p-1) then .inr (shorten p I s ps hn, decodeWord p I s ps)
      else .inl (bruteWitness s)
  else .inl (bruteWitness s)

theorem erase_boundedWitnessStep {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D)
    (I : InverseData p P.family) (s : Verifier) :
    eraseStep (boundedWitnessStep E p B D P I s) = boundedStep E p B D P I s := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [boundedWitnessStep,boundedStep,eraseStep,hn,hs]
    | none =>
      by_cases hz : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length=0
      · simp [boundedWitnessStep,boundedStep,eraseStep,hn,hs,hz]
      · by_cases hc : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length ≤ 2^(p-1)
        · simp [boundedWitnessStep,boundedStep,eraseStep,hn,hs,hz,hc]
        · simp [boundedWitnessStep,boundedStep,eraseStep,hn,hs,hz,hc,bruteWitness,brute]
  · simp [boundedWitnessStep,boundedStep,eraseStep,hn,bruteWitness,brute]

theorem bounded_terminal_witness_sound {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D)
    (I : InverseData p P.family) (s : Verifier) (w : Witness)
    (h : boundedWitnessStep E p B D P I s = .inl (some w)) : Accept s.n s.o s.gs w := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some u =>
      have he : u=w := by simpa [boundedWitnessStep,hn,hs] using h
      subst u
      exact small_scan_sound _ _ _ _ _ _ hs
    | none =>
      by_cases hz : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length=0
      · simp [boundedWitnessStep,hn,hs,hz] at h
      · by_cases hc : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length ≤ 2^(p-1)
        · simp [boundedWitnessStep,hn,hs,hz,hc] at h
        · exact bruteWitness_sound s w (by simpa [boundedWitnessStep,hn,hs,hz,hc] using h)
  · exact bruteWitness_sound s w (by simpa [boundedWitnessStep,hn] using h)

theorem bounded_continuation_decoder_sound {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D)
    (I : InverseData p P.family) (s t : Verifier) (f : Witness → Witness)
    (h : boundedWitnessStep E p B D P I s = .inr (t,f)) (u : Witness)
    (hu : Accept t.n t.o t.gs u) : Accept s.n s.o s.gs (f u) := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [boundedWitnessStep,hn,hs] at h
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      by_cases hz : ps.length=0
      · simp [boundedWitnessStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] at h
      · by_cases hc : ps.length ≤ 2^(p-1)
        · have he : (shorten p I s ps hn,decodeWord p I s ps) = (t,f) := by
            simpa [boundedWitnessStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          have ht : shorten p I s ps hn = t := congrArg Prod.fst he
          have hf : decodeWord p I s ps = f := congrArg Prod.snd he
          rw [← hf]
          apply decodeWord_sound p I s ps hn u
          rw [ht]
          exact hu
        · simp [boundedWitnessStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
  · simp [boundedWitnessStep,hn] at h

theorem bounded_searchLoop_complete (m : Nat) (step : Verifier → SearchStep)
    (hterminal : ∀ s w, s.n ≤ m → step s = .inl w → VSat s → w.isSome=true)
    (hcontinue : ∀ s t f, s.n ≤ m → step s = .inr (t,f) → (VSat s → VSat t) ∧ t.n < s.n)
    (k : Nat) (s : Verifier) (hk : s.n < k) (hm : s.n ≤ m) (hs : VSat s) :
    ∃ w, searchLoop step k s = some w := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases he : step s with
    | inl v =>
      have hv := hterminal s v hm he hs
      cases v with
      | none => simp at hv
      | some w => exact ⟨w,by simp [searchLoop,he]⟩
    | inr tf =>
      obtain ⟨t,f⟩ := tf
      have ht := hcontinue s t f hm he
      obtain ⟨u,hu⟩ := ih t (by omega) (by omega) (ht.1 hs)
      exact ⟨f u,by simp [searchLoop,he,hu]⟩

def boundedSearch {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D)
    (I : InverseData p P.family) (s : Verifier) : Option Witness :=
  searchLoop (boundedWitnessStep E p B D P I) (s.n+1) s

-- This theorem supplies the original input witness, not just a decision bit.
-- ProjectionData, InverseData and all resource obligations remain explicit.
theorem bounded_conditional_search {m : Nat} (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat)
    (P : BoundedProjectionData m p B D) (I : InverseData p P.family)
    (hp : 0 < p) (hD : 0 < D) (hd : D ≤ 2^p) (s : Verifier) (hm : s.n ≤ m) :
    (∀ w, boundedSearch E p B D P I s = some w → Accept s.n s.o s.gs w) ∧
    (VSat s ↔ ∃ w, boundedSearch E p B D P I s = some w) := by
  let step := boundedWitnessStep E p B D P I
  have hs : ∀ w, boundedSearch E p B D P I s = some w → Accept s.n s.o s.gs w := by
    intro w hw
    exact searchLoop_sound step (bounded_terminal_witness_sound E p B D P I)
      (bounded_continuation_decoder_sound E p B D P I) (s.n+1) s w hw
  refine ⟨hs,⟨?_,?_⟩⟩
  · intro hsat
    apply bounded_searchLoop_complete m step _ _ (s.n+1) s (by omega) hm hsat
    · intro t w htm hw hst
      have he := erase_boundedWitnessStep E p B D P I t
      change boundedWitnessStep E p B D P I t = .inl w at hw
      rw [hw] at he
      exact (bounded_step_terminal E hE p B D P I hD hd t htm w.isSome (by simpa [eraseStep] using he.symm)).mpr hst
    · intro t u f htm htu
      have he := erase_boundedWitnessStep E p B D P I t
      change boundedWitnessStep E p B D P I t = .inr (u,f) at htu
      rw [htu] at he
      have hc := bounded_step_continue E hE p B D P I hp hD hd t u htm (by simpa [eraseStep] using he.symm)
      exact ⟨hc.1.mpr,hc.2⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,hs w hw⟩

theorem bounded_step_gate_growth {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D) (I : InverseData p P.family)
    (s t : Verifier) (hnm : s.n ≤ m) (hq : (P.family s.n).length ≤ qCap m) (hk : 2^p ≤ kCap m)
    (h : boundedStep E p B D P I s=.inr t) : t.n ≤ m ∧ t.gs.length ≤ s.gs.length+layerCost m (qCap m*kCap m) := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [boundedStep,hn,hs] at h
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      have hps : ps.length ≤ qCap m*kCap m := le_trans (pairs_count E s.n s.o D p s.gs (P.family s.n) (P.width s.n hnm)) (Nat.mul_le_mul hq hk)
      by_cases hz : ps.length=0
      · simp [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] at h
      · by_cases hc : ps.length ≤ 2^(p-1)
        · have he : shorten p I s ps hn=t := by simpa [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          subst t
          exact ⟨by change s.n-1 ≤ m; omega,shorten_gate_bound p I s ps hn m _ hnm hps⟩
        · simp [boundedStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
  · simp [boundedStep,hn] at h

theorem bounded_trace_resource {m : Nat} (E : Enumerator) (p B D : Nat) (P : BoundedProjectionData m p B D) (I : InverseData p P.family)
    (s : Verifier) (hn : s.n ≤ m) (hg : s.gs.length ≤ m)
    (hq : ∀ n ≤ m, (P.family n).length ≤ qCap m) (hk : 2^p ≤ kCap m) (j : Nat) (hj : j ≤ m) :
    let t := traceState (boundedStep E p B D P I) s j
    t.n ≤ m ∧ t.gs.length ≤ gCap m := by
  let step := boundedStep E p B D P I
  let t := traceState step s
  have hw : ∀ j, (t j).n ≤ m := by
    intro j; induction j with
    | zero => exact hn
    | succ j ih =>
      cases he : step (t j) with
      | inl a =>
        have ht : t (j+1)=t j := by change (match step (t j) with | .inl _ => t j | .inr u => u)=t j; rw [he]
        rw [ht]; exact ih
      | inr u =>
        have h' := (bounded_step_gate_growth E p B D P I (t j) u ih (hq _ ih) hk he).1
        have ht : t (j+1)=u := by change (match step (t j) with | .inl _ => t j | .inr u => u)=u; rw [he]
        rw [ht]; exact h'
  have hstep : ∀ j, (t (j+1)).gs.length ≤ (t j).gs.length+layerCost m (qCap m*kCap m) := by
    intro j
    cases he : step (t j) with
    | inl a =>
      have ht : t (j+1)=t j := by change (match step (t j) with | .inl _ => t j | .inr u => u)=t j; rw [he]
      rw [ht]; omega
    | inr u =>
      have h' := (bounded_step_gate_growth E p B D P I (t j) u (hw j) (hq _ (hw j)) hk he).2
      have ht : t (j+1)=u := by change (match step (t j) with | .inl _ => t j | .inr u => u)=u; rw [he]
      rw [ht]; exact h'
  exact ⟨hw j,global_gate_bound m (fun j => (t j).gs.length) hg hstep j hj⟩

theorem bounded_selected_pairs_fit {m : Nat} (E : Enumerator) (p B z h : Nat)
    (P : BoundedProjectionData m p B (z^3)) (s : Verifier) (hm : s.n ≤ m)
    (hp : 0<p) (hz : 0<z) (hd : z^3 ≤ 2^p)
    (hq : (P.family s.n).length ≤ 16*z^2) (hh : 64*h ≤ z)
    (hR : ∀ rows ∈ P.family s.n,
      Nat.log 2 (recordsFor E s.n s.o (z^3) s.gs rows).length+1 ≤ h) :
    (selectedPairs E s.n s.o (z^3) s.gs (P.family s.n)).length ≤ 2^(p-1) := by
  have hR' : ∀ rows ∈ P.family s.n,
      roundBudget (2^p) (z^3) (recordsFor E s.n s.o (z^3) s.gs rows).length ≤
        (2^p/(z^3)+1)*h := by
    intro rows hm
    unfold roundBudget
    exact Nat.mul_le_mul_left _ (hR rows hm)
  have htot := total_pair_budget E s.n s.o (z^3) p ((2^p/(z^3)+1)*h) s.gs
    (P.family s.n) (by positivity) hd (P.width s.n hm) hR'
  have hq' := Nat.mul_le_mul_right ((2^p/(z^3)+1)*h) hq
  have hhalf := pc_half_cap z (2^p) h hz hd hh
  have he : 2^p/2 = 2^(p-1) := by
    cases p with
    | zero => omega
    | succ p =>
      rw [pow_succ]
      change (2^p*2)/2 = 2^p
      omega
  rw [← he]
  exact htot.trans (hq'.trans hhalf)

theorem restrict_step {m p B D : Nat} (E : Enumerator) (P : ProjectionData p B D)
    (I : InverseData p P.family) (s : Verifier) :
    boundedStep E p B D (restrictProjection m p B D P) I s = censusStep E p B D P I s := rfl

theorem restrict_witnessStep {m p B D : Nat} (E : Enumerator) (P : ProjectionData p B D)
    (I : InverseData p P.family) (s : Verifier) :
    boundedWitnessStep E p B D (restrictProjection m p B D P) I s = witnessStep E p B D P I s := rfl

end ProjectedCensusFV2Bounded

#print axioms ProjectedCensusFV2Bounded.restrictProjection
#print axioms ProjectedCensusFV2Bounded.boundedProjectionDataOf
#print axioms ProjectedCensusFV2Bounded.boundedStep
#print axioms ProjectedCensusFV2Bounded.bounded_step_hit
#print axioms ProjectedCensusFV2Bounded.bounded_step_terminal
#print axioms ProjectedCensusFV2Bounded.bounded_step_continue
#print axioms ProjectedCensusFV2Bounded.boundedWitnessStep
#print axioms ProjectedCensusFV2Bounded.erase_boundedWitnessStep
#print axioms ProjectedCensusFV2Bounded.bounded_terminal_witness_sound
#print axioms ProjectedCensusFV2Bounded.bounded_continuation_decoder_sound
#print axioms ProjectedCensusFV2Bounded.bounded_searchLoop_complete
#print axioms ProjectedCensusFV2Bounded.boundedSearch
#print axioms ProjectedCensusFV2Bounded.bounded_conditional_search
#print axioms ProjectedCensusFV2Bounded.bounded_step_gate_growth
#print axioms ProjectedCensusFV2Bounded.bounded_trace_resource
#print axioms ProjectedCensusFV2Bounded.bounded_selected_pairs_fit
#print axioms ProjectedCensusFV2Bounded.restrict_step
#print axioms ProjectedCensusFV2Bounded.restrict_witnessStep
