module
public import Research.Combinatorics.ProjectedCensusFV8G

/-! Candidate witness-returning extension of FV8-G. The existing mathematical
projection and inverse interfaces are unchanged. No running-time claim here. -/
@[expose] public section
namespace ProjectedCensusFV2C
open ProjectedCensusFV8 ProjectedCensusFV8B ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G

abbrev Witness := List Bool
abbrev SearchStep := Sum (Option Witness) (Verifier × (Witness → Witness))

def bruteWitness (s : Verifier) : Option Witness :=
  firstAccepted (acceptB s.n s.o s.gs) ((List.range (2^s.n)).map (word s.n))

theorem bruteWitness_sound (s : Verifier) (w : Witness)
    (h : bruteWitness s = some w) : Accept s.n s.o s.gs w :=
  (acceptB_spec _ _ _ _).mp (firstAccepted_sound _ _ _ h).2

theorem bruteWitness_isSome (s : Verifier) : (bruteWitness s).isSome = true ↔ VSat s :=
  brute_correct s

def decodeWord {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family)
    (s : Verifier) (ps : List Pair) (u : Witness) : Witness :=
  (tableExprs s.n (inverseTable p I s.n ps)).map (eval (readWire u))

theorem decodeWord_sound {family : Nat → List (List Row)} (p : Nat) (I : InverseData p family)
    (s : Verifier) (ps : List Pair) (hn : p < s.n) (u : Witness)
    (hu : Accept (shorten p I s ps hn).n (shorten p I s ps hn).o
      (shorten p I s ps hn).gs u) : Accept s.n s.o s.gs (decodeWord p I s ps u) := by
  obtain ⟨hl,ha⟩ := hu
  have hl' : u.length = s.n-1 := hl
  rw [shorten_eval p I s ps hn u hl'] at ha
  have h : readWire (run (decodeWord p I s ps u) s.gs) s.o = true := by
    change (eval (readWire u) (validExpr (inverseTable p I s.n ps)) &&
      readWire (run (decodeWord p I s ps u) s.gs) s.o) = true at ha
    cases hv : eval (readWire u) (validExpr (inverseTable p I s.n ps)) <;>
      simp [hv] at ha
    exact ha
  exact ⟨by simp [decodeWord,tableExprs],h⟩

def witnessStep (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D)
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

def eraseStep : SearchStep → Sum Bool Verifier
  | .inl w => .inl w.isSome
  | .inr (t,_) => .inr t

theorem erase_witnessStep (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D)
    (I : InverseData p P.family) (s : Verifier) :
    eraseStep (witnessStep E p B D P I s) = censusStep E p B D P I s := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [witnessStep,censusStep,eraseStep,hn,hs]
    | none =>
      by_cases hz : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length=0
      · simp [witnessStep,censusStep,eraseStep,hn,hs,hz]
      · by_cases hc : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length ≤ 2^(p-1)
        · simp [witnessStep,censusStep,eraseStep,hn,hs,hz,hc]
        · simp [witnessStep,censusStep,eraseStep,hn,hs,hz,hc,bruteWitness,brute]
  · simp [witnessStep,censusStep,eraseStep,hn,bruteWitness,brute]

theorem terminal_witness_sound (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D)
    (I : InverseData p P.family) (s : Verifier) (w : Witness)
    (h : witnessStep E p B D P I s = .inl (some w)) : Accept s.n s.o s.gs w := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some u =>
      have he : u=w := by simpa [witnessStep,hn,hs] using h
      subst u
      exact small_scan_sound _ _ _ _ _ _ hs
    | none =>
      by_cases hz : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length=0
      · simp [witnessStep,hn,hs,hz] at h
      · by_cases hc : (selectedPairs E s.n s.o D s.gs (P.family s.n)).length ≤ 2^(p-1)
        · simp [witnessStep,hn,hs,hz,hc] at h
        · exact bruteWitness_sound s w (by simpa [witnessStep,hn,hs,hz,hc] using h)
  · exact bruteWitness_sound s w (by simpa [witnessStep,hn] using h)

theorem continuation_decoder_sound (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D)
    (I : InverseData p P.family) (s t : Verifier) (f : Witness → Witness)
    (h : witnessStep E p B D P I s = .inr (t,f)) (u : Witness)
    (hu : Accept t.n t.o t.gs u) : Accept s.n s.o s.gs (f u) := by
  by_cases hn : p < s.n
  · cases hs : smallScan E s.n s.o B s.gs with
    | some w => simp [witnessStep,hn,hs] at h
    | none =>
      let ps := selectedPairs E s.n s.o D s.gs (P.family s.n)
      by_cases hz : ps.length=0
      · simp [witnessStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz] at h
      · by_cases hc : ps.length ≤ 2^(p-1)
        · have he : (shorten p I s ps hn,decodeWord p I s ps) = (t,f) := by
            simpa [witnessStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] using h
          have ht : shorten p I s ps hn = t := congrArg Prod.fst he
          have hf : decodeWord p I s ps = f := congrArg Prod.snd he
          rw [← hf]
          apply decodeWord_sound p I s ps hn u
          rw [ht]
          exact hu
        · simp [witnessStep,hn,hs,← show ps=selectedPairs E s.n s.o D s.gs (P.family s.n) from rfl,hz,hc] at h
  · simp [witnessStep,hn] at h

-- Fuel-bounded executable search. Only one recursive verifier is visited;
-- unwind the stored decoder functions on the returned word.
def searchLoop (step : Verifier → SearchStep) : Nat → Verifier → Option Witness
  | 0, _ => none
  | k+1, s => match step s with
    | .inl w => w
    | .inr (t,f) => (searchLoop step k t).map f

theorem searchLoop_sound (step : Verifier → SearchStep)
    (hterminal : ∀ s w, step s = .inl (some w) → Accept s.n s.o s.gs w)
    (hdecode : ∀ s t f, step s = .inr (t,f) → ∀ u,
      Accept t.n t.o t.gs u → Accept s.n s.o s.gs (f u))
    (k : Nat) (s : Verifier) (w : Witness)
    (h : searchLoop step k s = some w) : Accept s.n s.o s.gs w := by
  induction k generalizing s w with
  | zero => simp [searchLoop] at h
  | succ k ih =>
    cases he : step s with
    | inl v =>
      have hv : v=some w := by simpa [searchLoop,he] using h
      exact hterminal s w (he.trans (congrArg Sum.inl hv))
    | inr tf =>
      obtain ⟨t,f⟩ := tf
      cases hr : searchLoop step k t with
      | none => simp [searchLoop,he,hr] at h
      | some u =>
        have hf : f u=w := by simpa [searchLoop,he,hr] using h
        rw [← hf]
        exact hdecode s t f he u (ih t u hr)

theorem searchLoop_complete (step : Verifier → SearchStep)
    (hterminal : ∀ s w, step s = .inl w → VSat s → w.isSome=true)
    (hcontinue : ∀ s t f, step s = .inr (t,f) → (VSat s → VSat t) ∧ t.n < s.n)
    (k : Nat) (s : Verifier) (hk : s.n < k) (hs : VSat s) :
    ∃ w, searchLoop step k s = some w := by
  induction k generalizing s with
  | zero => omega
  | succ k ih =>
    cases he : step s with
    | inl v =>
      have hv := hterminal s v he hs
      cases v with
      | none => simp at hv
      | some w => exact ⟨w,by simp [searchLoop,he]⟩
    | inr tf =>
      obtain ⟨t,f⟩ := tf
      have ht := hcontinue s t f he
      obtain ⟨u,hu⟩ := ih t (by omega) (ht.1 hs)
      exact ⟨f u,by simp [searchLoop,he,hu]⟩

def search (E : Enumerator) (p B D : Nat) (P : ProjectionData p B D)
    (I : InverseData p P.family) (s : Verifier) : Option Witness :=
  searchLoop (witnessStep E p B D P I) (s.n+1) s

-- This theorem supplies the original input witness, not just a decision bit.
-- ProjectionData, InverseData and all resource obligations remain explicit.
theorem conditional_search (E : Enumerator) (hE : SingletonCoverage E) (p B D : Nat)
    (P : ProjectionData p B D) (I : InverseData p P.family)
    (hp : 0 < p) (hD : 0 < D) (hd : D ≤ 2^p) (s : Verifier) :
    (∀ w, search E p B D P I s = some w → Accept s.n s.o s.gs w) ∧
    (VSat s ↔ ∃ w, search E p B D P I s = some w) := by
  let step := witnessStep E p B D P I
  have hs : ∀ w, search E p B D P I s = some w → Accept s.n s.o s.gs w := by
    intro w hw
    exact searchLoop_sound step (terminal_witness_sound E p B D P I)
      (continuation_decoder_sound E p B D P I) (s.n+1) s w hw
  refine ⟨hs,⟨?_,?_⟩⟩
  · intro hsat
    apply searchLoop_complete step _ _ (s.n+1) s (by omega) hsat
    · intro t w hw hst
      have he := erase_witnessStep E p B D P I t
      change witnessStep E p B D P I t = .inl w at hw
      rw [hw] at he
      exact (step_terminal E hE p B D P I hD hd t w.isSome (by simpa [eraseStep] using he.symm)).mpr hst
    · intro t u f htu
      have he := erase_witnessStep E p B D P I t
      change witnessStep E p B D P I t = .inr (u,f) at htu
      rw [htu] at he
      have hc := step_continue E hE p B D P I hp hD hd t u (by simpa [eraseStep] using he.symm)
      exact ⟨hc.1.mpr,hc.2⟩
  · rintro ⟨w,hw⟩
    exact ⟨w,hs w hw⟩

end ProjectedCensusFV2C
#print axioms ProjectedCensusFV2C.bruteWitness_sound
#print axioms ProjectedCensusFV2C.bruteWitness_isSome
#print axioms ProjectedCensusFV2C.decodeWord_sound
#print axioms ProjectedCensusFV2C.erase_witnessStep
#print axioms ProjectedCensusFV2C.terminal_witness_sound
#print axioms ProjectedCensusFV2C.continuation_decoder_sound
#print axioms ProjectedCensusFV2C.searchLoop_sound
#print axioms ProjectedCensusFV2C.searchLoop_complete
#print axioms ProjectedCensusFV2C.conditional_search
