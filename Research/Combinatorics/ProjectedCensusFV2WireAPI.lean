module
public import Research.Combinatorics.ProjectedCensusFV2WireBounds
public import Research.Combinatorics.ProjectedCensusFV2DirectBounds

@[expose] public section
namespace ProjectedCensusFV2WireAPI
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Masks
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Fallback ProjectedCensusFV2Uniform
open ProjectedCensusFV2DirectBounds

def gateOK (n : ℕ) (g : Gate) : Decidable (g.valid n) := by
  cases g <;> unfold Gate.valid <;> infer_instance

def valid (n : ℕ) : (gs : List Gate) → Decidable (wellFormed n gs)
  | [] => isTrue trivial
  | g::gs =>
    let _ := gateOK n g
    let _ := valid (n+1) gs
    inferInstanceAs (Decidable (g.valid n ∧ wellFormed (n+1) gs))

def decode (w : Word) : Option (Verifier × ℕ) := do
  let (n,d,o,gs,[]) ← parse w | none
  let _ := valid n gs
  if hw : wellFormed n gs then
    if ho : o < n+gs.length then
      if d ≤ n then some (⟨n,o,gs,hw,ho⟩,d) else none
    else none
  else none

theorem roundtrip (s : Verifier) (d : ℕ) (hd : d ≤ s.n) :
    decode (encode s d) = some (s,d) := by
  have h := (codec s d []).1
  rw [List.append_nil] at h
  simp [decode,h,s.hw,s.ho,hd]

def serializeAlgorithm (E : CircuitList) (w : Word) : Word :=
  match decode w with
  | none => serialize []
  | some (s,d) => serialize (E s d)

def readReply (y : Word) := (parseList y.length y).getD []

theorem parse_bound (fuel : ℕ) (y : Word) (xs : List Word)
    (h : parseList fuel y = some xs) : xs.length ≤ fuel := by
  induction fuel generalizing y xs with
  | zero =>
    unfold parseList at h
    split at h <;> simp_all
  | succ n ih =>
    unfold parseList at h
    split at h
    · cases h; simp
    · rename_i k tail eq
      obtain rfl := Nat.succ.inj eq
      cases he : parseEntry tail with
      | none => simp [he] at h
      | some p =>
        cases hy : parseList n p.2 with
        | none => simp [he,hy] at h
        | some ys =>
          simp [he,hy] at h
          subst xs
          exact Nat.succ_le_succ (ih _ _ hy)
    · contradiction

theorem read_bound (y : Word) : (readReply y).length ≤ y.length := by
  unfold readReply
  cases h : parseList y.length y with
  | none => exact Nat.zero_le _
  | some xs => exact parse_bound _ _ xs h

def adapt (E : Word → Word) : CircuitList :=
  fun s d => readReply (E (encode s d))

theorem adapt_serialize (E : CircuitList) (s : Verifier) (d : ℕ) (hd : d ≤ s.n) :
    adapt (serializeAlgorithm E) s d = E s d := by
  simp [adapt,serializeAlgorithm,roundtrip s d hd,readReply,reply_roundtrip _ _ (reply_count _)]

def Singleton (E : Word → Word) :=
  ∀ (s : Verifier) d, d ≤ s.n → ∀ z, feasible s d z → (∀ x, feasible s d x → x = z) →
    z ∈ readReply (E (encode s d))

def Writes (E : Word → Word) (a A : ℕ) :=
  ∀ (s : Verifier) d, d ≤ s.n → (E (encode s d)).length ≤ clock a A (encode s d).length

def linearSize : Bound := ProjectedCensusFV2Envelope.input + (4*ProjectedCensusFV2Envelope.input+1)

theorem reply_bound (E : Word → Word) (a A : ℕ) (h : Writes E a A) :
    ReplyBound (toCNF (adapt E)) a (exponent a A (upper linearSize)) := by
  intro cs d
  let s := verifier (extent cs d) cs (extent_spec cs d).2
  have hd : d ≤ s.n := (extent_spec cs d).1
  have e := initial_bound _ _ (extent_spec cs d).2
  have size : s.n+s.gs.length ≤ linearSize.val (cnfSize cs d) := by
    change s.n+s.gs.length ≤ cnfSize cs d+(4*cnfSize cs d+1)
    apply (Nat.add_le_add e.1 e.2).trans
    unfold budget cnfSize
    omega
  exact (read_bound _).trans ((h s d hd).trans
    (clock_transfer a A _ _ _ (wire_bound linearSize s d _ size hd)))

theorem reconstruction (E : Word → Word) (a A : ℕ) (ha : 1 ≤ a)
    (cov : Singleton E) (writes : Writes E a A) :
    VerifiedSearch (adapt E) :=
  ⟨cov,eventual_no_fallback _ _ _ ha (reply_bound E a A writes),search_spec _ cov⟩

end ProjectedCensusFV2WireAPI

#print axioms ProjectedCensusFV2WireAPI.gateOK
#print axioms ProjectedCensusFV2WireAPI.valid
#print axioms ProjectedCensusFV2WireAPI.decode
#print axioms ProjectedCensusFV2WireAPI.roundtrip
#print axioms ProjectedCensusFV2WireAPI.serializeAlgorithm
#print axioms ProjectedCensusFV2WireAPI.readReply
#print axioms ProjectedCensusFV2WireAPI.parse_bound
#print axioms ProjectedCensusFV2WireAPI.read_bound
#print axioms ProjectedCensusFV2WireAPI.adapt
#print axioms ProjectedCensusFV2WireAPI.adapt_serialize
#print axioms ProjectedCensusFV2WireAPI.Singleton
#print axioms ProjectedCensusFV2WireAPI.Writes
#print axioms ProjectedCensusFV2WireAPI.linearSize
#print axioms ProjectedCensusFV2WireAPI.reply_bound
#print axioms ProjectedCensusFV2WireAPI.reconstruction
