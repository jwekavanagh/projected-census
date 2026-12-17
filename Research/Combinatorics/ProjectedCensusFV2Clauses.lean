module
public import Research.Combinatorics.ProjectedCensusFV2Literal

@[expose] public section
namespace ProjectedCensusFV2Clauses
open ProjectedCensusFV2Transducer ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec
open ProjectedCensusFV2Envelope (entry)
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G
open ProjectedCensusFV2Masks (indexed SAT formula_roundtrip)
open ProjectedCensusFV2Original (ValidWitness)
open ProjectedCensusFV2Reader ProjectedCensusFV2Headers ProjectedCensusFV2Literal

def valid (w : Word) (c : Clause) := ∀ l ∈ c, l.1 < w.length

theorem hit (h : Bool) (w : Word) (i : ℕ) (b : Bool) (cs : Clause) :
    ((h || readWire w i == b) = true ∨ clauseSat (readWire w) cs) ↔
    (h = true ∨ clauseSat (readWire w) ((i,b)::cs)) := by
  simp [clauseSat,or_assoc]

theorem literals (n : ℕ) (h : Bool) (w y z : Word) :
    Yes (state (.lit h) w y (List.replicate n true ++ false::z)) ↔
      ∃ (c : Clause) (t : Word), c.length = n ∧ y = encodeLits c ++ t ∧ valid w c ∧
        (h = true ∨ clauseSat (readWire w) c) ∧ Yes (state .clause w t z) := by
  induction n generalizing y h with
  | zero =>
    simp only [List.replicate_zero,List.nil_append,List.length_eq_zero_iff]
    cases h
    · exact iff_of_false (reject rfl) (by simp [clauseSat])
    · simpa [encodeLits,valid] using
        (forward (s := state (.lit true) w y (false::z)) (t := state .clause w y z) rfl)
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,read_one]
    constructor
    · rintro ⟨i,hi,b,u,rfl,e⟩
      obtain ⟨c,t,hc,rfl,hv,ok,rest⟩ := (ih _ _).mp e
      refine ⟨(i,b)::c,t,by simp [hc],by simp [encodeLits],?_,(hit _ _ _ _ _).mp ok,rest⟩
      intro l hl
      rcases List.mem_cons.mp hl with rfl|hl
      · exact hi
      · exact hv _ hl
    · rintro ⟨c,t,hc,rfl,hv,ok,rest⟩
      cases c with
      | nil => simp at hc
      | cons l c =>
        obtain ⟨i,b⟩ := l
        refine ⟨i,hv (i,b) (by simp),b,encodeLits c ++ t,by simp [encodeLits],?_⟩
        exact (ih _ _).mpr ⟨c,t,by simpa using hc,rfl,
          fun l hl => hv _ (by simp [hl]),(hit _ _ _ _ _).mpr ok,rest⟩

theorem clauses (m : ℕ) (w y : Word) :
    Yes (state .clause w y (List.replicate m true)) ↔
    ∃ cs : CNF, cs.length = m ∧ y = encodeClauses cs ∧ indexed w.length cs ∧
      cnfSat (readWire w) cs := by
  induction m generalizing y with
  | zero =>
    simp only [List.replicate_zero,List.length_eq_zero_iff]
    cases y with
    | nil =>
      simp only [forward (s := state .clause w [] [])
        (t := ⟨.done,w,[],[],[true]⟩) rfl,terminal (s := ⟨.done,w,[],[],[true]⟩) rfl]
      simp [encodeClauses,indexed,cnfSat]
    | cons b y => exact iff_of_false (reject rfl) (by simp [encodeClauses])
  | succ m ih =>
    let z := List.replicate m true
    rw [List.replicate_succ,forward (s := state .clause w y (true::z))
      (t := state .sep w y z) (by cases y <;> rfl),forward (s := state .sep w y z)
      (t := state .size w y (false::z)) rfl,count _ _ _ _ (Or.inr rfl)]
    simp only [show (if PC.size = .count then PC.clause else .lit false) = .lit false by decide]
    constructor
    · rintro ⟨n,u,rfl,h⟩
      obtain ⟨c,t,rfl,rfl,hc,sat,rest⟩ := (literals n false w u z).mp h
      obtain ⟨cs,len,rfl,idx,ok⟩ := (ih _).mp rest
      refine ⟨c::cs,by simp [len],by simp [encodeClauses],?_,sat.resolve_left (by decide),ok⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact hc
      · exact idx _ ha
    · rintro ⟨cs,len,rfl,idx,ok⟩
      cases cs with
      | nil => simp at len
      | cons c cs =>
        refine ⟨c.length,encodeLits c ++ encodeClauses cs,by simp [encodeClauses],?_⟩
        apply (literals _ _ _ _ _).mpr
        exact ⟨c,_,rfl,rfl,idx c (by simp),Or.inr ok.1,
          (ih _).mpr ⟨cs,by simpa using len,rfl,fun c hc => idx _ (by simp [hc]),ok.2⟩⟩

theorem check (x w : Word) :
    Yes (state .raw (entry x ++ w) [] []) ↔ ValidWitness x w := by
  rw [paired,List.append_nil,reverse,List.reverse_reverse,List.append_nil,vars]
  simp only [List.reverse_nil,List.nil_append]
  constructor
  · rintro ⟨y,rfl,h⟩
    obtain ⟨m,t,rfl,e⟩ := (count .count _ _ _ (Or.inl rfl)).mp h
    simp only [List.append_nil,↓reduceIte] at e
    obtain ⟨cs,rfl,rfl,idx,ok⟩ := (clauses _ _ _).mp e
    exact ⟨_,cs,by simp [encodeCNF],idx,rfl,ok⟩
  · rintro ⟨n,cs,rfl,idx,rfl,ok⟩
    refine ⟨encodeNat cs.length ++ encodeClauses cs,by simp [encodeCNF],?_⟩
    apply (count .count _ _ _ (Or.inl rfl)).mpr
    exact ⟨cs.length,_,rfl,by simpa using (clauses cs.length w (encodeClauses cs)).mpr ⟨cs,rfl,rfl,idx,ok⟩⟩

end ProjectedCensusFV2Clauses

#print axioms ProjectedCensusFV2Clauses.valid
#print axioms ProjectedCensusFV2Clauses.hit
#print axioms ProjectedCensusFV2Clauses.literals
#print axioms ProjectedCensusFV2Clauses.clauses
#print axioms ProjectedCensusFV2Clauses.check
