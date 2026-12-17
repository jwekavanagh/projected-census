module
public import Research.Combinatorics.ProjectedCensusFV2Fallback

/-! Explicit circuit strings with binary wire addresses. Input count, projected
width and gate count have unary headers. All addresses have one common width
derived from the header. Binary gates carry the four truth-table bits. -/
@[expose] public section
namespace ProjectedCensusFV2WireCodec
open ProjectedCensusFV8 ProjectedCensusFV8C ProjectedCensusFV8D
open ProjectedCensusFV8E ProjectedCensusFV8F ProjectedCensusFV8G
open ProjectedCensusFV2Envelope ProjectedCensusFV2Original ProjectedCensusFV2Masks

abbrev Word := List Bool

def gate (b : ℕ) : Gate → Word
  | .constant v => [false,v]
  | .binary i j a u c d => true :: (word b i ++ word b j ++ [a,u,c,d])

def readGate (b : ℕ) : Word → Option (Gate × Word)
  | false :: v :: rest => some (.constant v,rest)
  | true :: tail =>
    let i := msbValue (tail.take b)
    let r := tail.drop b
    let j := msbValue (r.take b)
    match r.drop b with
    | a::u::c::d::rest => some (.binary i j a u c d,rest)
    | _ => none
  | _ => none

theorem cut (b i : ℕ) (rest : Word) (h : i < 2^b) :
    msbValue ((word b i ++ rest).take b) = i ∧ (word b i ++ rest).drop b = rest := by
  have e := word_length b i
  have take : (word b i ++ rest).take b = word b i := by
    simpa only [e] using List.take_left (l₁ := word b i) (l₂ := rest)
  exact ⟨by rw [take,word_value _ _ h],by simpa only [e] using List.drop_left (l₁ := word b i) (l₂ := rest)⟩

theorem gate_spec (b n : ℕ) (g : Gate) (valid : g.valid n) (hn : n ≤ 2^b) (tail : Word) :
    readGate b (gate b g ++ tail) = some (g,tail) ∧ (gate b g).length ≤ 2*b+5 := by
  cases g with
  | constant v => exact ⟨rfl,by simp [gate]⟩
  | binary i j a u c d =>
    change i < n ∧ j < n at valid
    have hi := fun r => cut b i r (valid.1.trans_le hn)
    have hj := fun r => cut b j r (valid.2.trans_le hn)
    constructor
    · simp only [gate,List.cons_append,List.append_assoc,readGate,(hi _).1,(hi _).2,
        (hj _).1,(hj _).2]
      rfl
    · simp [gate,word_length]; omega

def payload (b : ℕ) : List Gate → Word
  | [] => []
  | g::gs => gate b g ++ payload b gs

def readPayload (b : ℕ) : ℕ → Word → Option (List Gate × Word)
  | 0,w => some ([],w)
  | r+1,w => do
    let (g,tail) ← readGate b w
    let (gs,rest) ← readPayload b r tail
    return (g::gs,rest)

theorem payload_spec (b n : ℕ) (gs : List Gate) (valid : wellFormed n gs)
    (hn : n+gs.length ≤ 2^b) (tail : Word) :
    readPayload b gs.length (payload b gs ++ tail) = some (gs,tail) ∧
      (payload b gs).length ≤ gs.length*(2*b+5) := by
  induction gs generalizing n with
  | nil => exact ⟨rfl,by simp [payload]⟩
  | cons g gs ih =>
    rw [List.length_cons] at hn
    obtain ⟨a,u⟩ := gate_spec b n g valid.1 (by omega) (payload b gs ++ tail)
    obtain ⟨e,v⟩ := ih (n+1) valid.2 (by omega)
    constructor
    · simp [payload,List.append_assoc,readPayload,a,e]
    · rw [payload,List.length_append,List.length_cons,Nat.succ_mul]; omega

def encode (s : Verifier) (d : ℕ) : Word :=
  let b := bits (s.n+s.gs.length)
  encodeNat s.n ++ encodeNat d ++ encodeNat s.gs.length ++ word b s.o ++ payload b s.gs

def parse (w : Word) : Option (ℕ × ℕ × ℕ × List Gate × Word) := do
  let (n,r) ← parseNat w
  let (d,r) ← parseNat r
  let (k,r) ← parseNat r
  let b := bits (n+k)
  let (gs,tail) ← readPayload b k (r.drop b)
  return (n,d,msbValue (r.take b),gs,tail)

theorem codec (s : Verifier) (d : ℕ) (tail : Word) :
    parse (encode s d ++ tail) = some (s.n,d,s.o,s.gs,tail) ∧
    s.n+s.gs.length ≤ (encode s d).length ∧
    (encode s d).length ≤ s.n+d+s.gs.length+3+bits (s.n+s.gs.length) +
      s.gs.length*(2*bits (s.n+s.gs.length)+5) := by
  let b := bits (s.n+s.gs.length)
  have cap : s.n+s.gs.length ≤ 2^b :=
    le_trans (Nat.le_add_right _ 2) (Nat.le_of_lt Nat.lt_log2_self)
  obtain ⟨e,le⟩ := payload_spec b _ _ s.hw cap tail
  obtain ⟨a,c⟩ := cut b s.o (payload b s.gs ++ tail) (s.ho.trans_le cap)
  constructor
  · simp only [encode,parse,List.append_assoc,nat_roundtrip]
    simp [b] at e a c
    simp [nat_roundtrip,a,c,e]
  · simp only [encode,encodeNat,List.length_append,List.length_singleton,
      List.length_replicate,word_length]
    unfold b at le
    omega

def upper (P : Bound) : Bound :=
  P+P+P+3+num (factor P)*(input+2)+P*(2*(num (factor P)*(input+2))+5)

theorem wire_bound (P : Bound) (s : Verifier) (d m : ℕ)
    (h : s.n+s.gs.length ≤ P.val m) (hd : d ≤ s.n) :
    (encode s d).length ≤ (upper P).val m := by
  have hlog : bits m ≤ m+2 := (Nat.log2_lt (n := m+2) (by omega)).mpr Nat.lt_two_pow_self
  have l := (log_transfer P m _ h).trans (Nat.mul_le_mul_left _ hlog)
  apply (codec s d []).2.2.trans
  let n := P.val m
  let b := factor P*(m+2)
  change _ ≤ n+n+n+3+b+n*(2*b+5)
  have h1 : s.n ≤ n := by unfold n; omega
  have h2 : s.gs.length ≤ n := by unfold n; omega
  have h3 : d ≤ n := hd.trans h1
  gcongr

end ProjectedCensusFV2WireCodec

#print axioms ProjectedCensusFV2WireCodec.gate
#print axioms ProjectedCensusFV2WireCodec.readGate
#print axioms ProjectedCensusFV2WireCodec.cut
#print axioms ProjectedCensusFV2WireCodec.gate_spec
#print axioms ProjectedCensusFV2WireCodec.payload
#print axioms ProjectedCensusFV2WireCodec.readPayload
#print axioms ProjectedCensusFV2WireCodec.payload_spec
#print axioms ProjectedCensusFV2WireCodec.encode
#print axioms ProjectedCensusFV2WireCodec.parse
#print axioms ProjectedCensusFV2WireCodec.codec
#print axioms ProjectedCensusFV2WireCodec.upper
#print axioms ProjectedCensusFV2WireCodec.wire_bound
