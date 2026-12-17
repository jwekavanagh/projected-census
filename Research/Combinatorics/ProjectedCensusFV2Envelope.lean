module
public import Init

/-! Natural-number majorants for the actual Section 4 query expressions.
Coefficients and degrees depend on the implementation, never on the enumerator. -/
@[expose] public section
namespace ProjectedCensusFV2Envelope

structure Bound where
  val : Nat → Nat
  coeff : Nat
  deg : Nat
  valid : ∀ m, val m ≤ coeff * (m+2)^deg

def num (k : Nat) : Bound := ⟨fun _ => k,k,0,by simp⟩
def input : Bound := ⟨fun m => m,1,1,by simp⟩

def Bound.add (a b : Bound) : Bound where
  val m := a.val m + b.val m
  coeff := a.coeff + b.coeff
  deg := max a.deg b.deg
  valid m := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.le_trans (a.valid m) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_left _ _))))
      (Nat.le_trans (b.valid m) (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by omega) (Nat.le_max_right _ _))))

def Bound.mul (a b : Bound) : Bound where
  val m := a.val m * b.val m
  coeff := a.coeff * b.coeff
  deg := a.deg + b.deg
  valid m := by
    rw [Nat.pow_add,Nat.mul_mul_mul_comm]
    exact Nat.mul_le_mul (a.valid m) (b.valid m)

def Bound.pow (a : Bound) (k : Nat) : Bound where
  val m := a.val m ^ k
  coeff := a.coeff ^ k
  deg := a.deg * k
  valid m := by
    rw [Nat.pow_mul,← Nat.mul_pow]
    exact Nat.pow_le_pow_left (a.valid m) _

instance : Add Bound := ⟨Bound.add⟩
instance : Mul Bound := ⟨Bound.mul⟩
instance : HPow Bound Nat Bound := ⟨Bound.pow⟩
instance (k : Nat) : OfNat Bound k := ⟨num k⟩

def q : Bound := 64*(input+2)^2
def k : Bound := q^4
def b : Bound := 16*(input+2)^4
def layer : Bound := (input+1)*(1+q*k*(6*input+6))+1
def gates : Bound := input+input*layer
def guardSize : Bound := 1+b*(10+18*input+input*(2*input+24))
def variables : Bound := b*input+b*(input+gates)+guardSize
def query : Bound := variables+2+(b*(4*gates+1)+4*guardSize+1)*(5+3*(variables+2))
def interfaceSize : Bound := query+b*input+1
def calls : Bound := (input+1)*(b+q*k)
def comparatorSize : Bound :=
  let N := input+gates+2*input+3
  N+2+(4*gates+1+4*(2*input+3)+1)*(5+3*(N+2))

theorem degrees :
    layer.deg = 12 ∧ gates.deg = 13 ∧ calls.deg = 11 ∧
    variables.deg = 17 ∧ interfaceSize.deg = 34 ∧ comparatorSize.deg = 26 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def bits (m : Nat) := (m+2).log2+1

theorem Bound.dyadic (a : Bound) (m : Nat) :
    a.val m ≤ 2^((a.coeff.log2+1+a.deg)*bits m) := by
  apply Nat.le_trans (a.valid m)
  rw [Nat.add_mul,Nat.pow_add,Nat.mul_comm a.deg, Nat.pow_mul 2 (bits m)]
  apply Nat.mul_le_mul
  · exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by unfold bits;omega)))
  · exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) _

def factor (a : Bound) := (a+2).coeff.log2+1+(a+2).deg+1

theorem log_transfer (a : Bound) (m n : Nat) (h : n ≤ a.val m) :
    bits n ≤ factor a * bits m := by
  have e : n+2 ≤ (a+2).val m := Nat.add_le_add_right h 2
  have u := Nat.le_trans e ((a+2).dyadic m)
  unfold factor
  rw [Nat.succ_mul]
  have l := (Nat.log2_lt (n := n+2) (by omega)).mpr
    (Nat.lt_of_le_of_lt u (Nat.pow_lt_pow_right (by decide : 1 < 2)
      (show ((a+2).coeff.log2+1+(a+2).deg)*bits m <
        ((a+2).coeff.log2+1+(a+2).deg)*bits m + bits m by unfold bits;omega)))
  exact l

def clock (a A n : Nat) := 2^(A*bits n^a)

def exponent (a A : Nat) (P : Bound) := A * (factor P)^a

theorem clock_transfer (a A : Nat) (P : Bound) (m n : Nat) (h : n ≤ P.val m) :
    clock a A n ≤ clock a (exponent a A P) m := by
  unfold clock exponent
  apply Nat.pow_le_pow_right (by decide)
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_transfer P m n h) _)

theorem clock_one (A n : Nat) : clock 1 A n ≤ (2*(n+2))^A := by
  unfold clock bits
  rw [Nat.pow_one,Nat.mul_comm,Nat.pow_mul,Nat.pow_succ 2 (n+2).log2,Nat.mul_comm 2 (n+2)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.log2_self_le (n := n+2) (by omega))) _

/-- A true bit starts each entry, followed by two bits per symbol and a
false delimiter. The final false bit terminates the outer list. -/
def entry : List Bool → List Bool
  | [] => [false]
  | b::bs => true :: b :: entry bs

def serialize : List (List Bool) → List Bool
  | [] => [false]
  | w::ws => true :: (entry w ++ serialize ws)

theorem reply_count (xs : List (List Bool)) : xs.length ≤ (serialize xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [serialize,List.length_cons,List.length_cons,List.length_append]
    omega

theorem retained (xs : List (List Bool)) {α β : Type}
    (parse : List Bool → Option α) (valid : α → Bool) (pack : α → β) :
    (((xs.filterMap parse).filter valid).map pack).length ≤ (serialize xs).length := by
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _)
    (Nat.le_trans (List.length_filterMap_le _ _) (reply_count xs))

theorem records {α : Type} (K L : Nat) (f : Nat → List α)
    (h : ∀ i < K, (f i).length ≤ L) :
    ((List.range K).flatMap f).length ≤ K*L := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [List.range_succ,List.flatMap_append,List.length_append,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (by simpa using h K (by omega))

def recordExponent (a A : Nat) := k.coeff.log2+1+k.deg + exponent a A interfaceSize

theorem record_budget (a A m K : Nat) (ha : 1 ≤ a) (hk : K ≤ k.val m)
    {α : Type} (f : Nat → List α)
    (h : ∀ i < K, ∃ n ≤ interfaceSize.val m, (f i).length ≤ clock a A n) :
    ((List.range K).flatMap f).length.log2 + 1 ≤ recordExponent a A * bits m^a + 1 := by
  have le := records K (clock a (exponent a A interfaceSize) m) f (fun i hi => by
    obtain ⟨n,hn,ht⟩ := h i hi
    exact Nat.le_trans ht (clock_transfer a A _ _ _ hn))
  have hk' : K ≤ 2^((k.coeff.log2+1+k.deg)*bits m^a) := by
    have l : bits m ≤ bits m^a := by
      have g := Nat.pow_le_pow_right (show 0 < bits m by unfold bits;omega) ha
      rwa [Nat.pow_one] at g
    exact Nat.le_trans hk (Nat.le_trans (k.dyadic m)
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ l)))
  have cap := Nat.le_trans le (Nat.mul_le_mul_right (clock a (exponent a A interfaceSize) m) hk')
  unfold clock at cap
  rw [← Nat.pow_add,← Nat.add_mul] at cap
  change ((List.range K).flatMap f).length.log2 + 1 ≤ _
  by_cases z : ((List.range K).flatMap f).length = 0
  · simp [z]
  · exact (Nat.log2_lt z).mpr (Nat.lt_of_le_of_lt cap
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
def parseEntry : List Bool → Option (List Bool × List Bool)
  | false::tail => some ([],tail)
  | true::b::tail => do
      let (xs,rest) ← parseEntry tail
      return (b::xs,rest)
  | _ => none

def parseList : Nat → List Bool → Option (List (List Bool))
  | _, [false] => some []
  | fuel+1, true::tail => do
      let (w,rest) ← parseEntry tail
      let ws ← parseList fuel rest
      return w::ws
  | _, _ => none

theorem entry_roundtrip (x tail : List Bool) :
    parseEntry (entry x ++ tail) = some (x,tail) := by
  induction x with
  | nil => rfl
  | cons b x ih => simp [entry,parseEntry,ih]

theorem reply_roundtrip (xs : List (List Bool)) (fuel : Nat) (h : xs.length ≤ fuel) :
    parseList fuel (serialize xs) = some xs := by
  induction xs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons x xs ih =>
    rw [List.length_cons] at h
    cases fuel with
    | zero => omega
    | succ fuel => simp [serialize, parseList,entry_roundtrip,ih fuel (by omega)]

theorem serialized_records (a A m K : Nat) (ha : 1 ≤ a) (hk : K ≤ k.val m)
    (replies : Nat → List (List Bool)) {α β : Type}
    (parse : Nat → List Bool → Option α) (valid : Nat → α → Bool) (pack : α → β)
    (h : ∀ i < K, ∃ n ≤ interfaceSize.val m, (serialize (replies i)).length ≤ clock a A n) :
    let f := fun i => (((replies i).filterMap (parse i)).filter (valid i)).map pack
    ((List.range K).flatMap f).length.log2 + 1 ≤ recordExponent a A * bits m^a + 1 := by
  intro f
  apply record_budget a A m K ha hk
  intro i hi
  obtain ⟨n,hn,hs⟩ := h i hi
  exact ⟨n,hn,Nat.le_trans (retained _ _ _ _) hs⟩

theorem bit_shift (m : Nat) (hm : 2 ≤ m) :
    bits m ≤ 2*(m.log2+1) := by
  have g : m+2 < 2^(m.log2+1+1) := by
    rw [Nat.pow_succ 2 (m.log2+1)]
    have := Nat.lt_log2_self (n := m)
    omega
  have h := (Nat.log2_lt (n := m+2) (by omega)).mpr g
  unfold bits
  omega

theorem twice_le_exp (k : Nat) (h : 3 ≤ k) : 2*(k+1) ≤ 2^k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases l : 3 ≤ k
    · rw [Nat.pow_succ]
      have := ih l
      omega
    · have e : k = 2 := by omega
      subst k
      decide

theorem power_dominated (C a : Nat) : ∃ N, ∀ n ≥ N, C*(n+1)^a ≤ 2^n := by
  induction a generalizing C with
  | zero =>
    refine ⟨C,fun n hn => ?_⟩
    rw [Nat.pow_zero,Nat.mul_one]
    exact Nat.le_trans hn (Nat.le_of_lt Nat.lt_two_pow_self)
  | succ a ih =>
    obtain ⟨N,h⟩ := ih (C*2^a)
    refine ⟨2*N+6,fun n hn => ?_⟩
    have bound : C*(n+1)^a ≤ 2^(n/2) := by
      apply Nat.le_trans _ (h (n/2) (by omega))
      rw [Nat.mul_assoc,← Nat.mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    have lin : n+1 ≤ 2^(n/2) := Nat.le_trans (by omega) (twice_le_exp (n/2) (by omega))
    rw [Nat.pow_succ,← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul bound lin)
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem dom (C a : Nat) : ∃ N, ∀ m ≥ N, C*(m.log2+1)^a ≤ m := by
  obtain ⟨N,h⟩ := power_dominated C a
  refine ⟨2^N,fun m hm => ?_⟩
  have pos := Nat.two_pow_pos N
  have nz : m ≠ 0 := by omega
  have le : N ≤ m.log2 := by
    by_cases l : m.log2 < N
    · have := (Nat.log2_lt nz).mp l
      omega
    · omega
  exact Nat.le_trans (h _ le) (Nat.log2_self_le nz)

theorem eventual_guard
    (a A : Nat) :
    ∃ N, ∀ m ≥ N, ∀ s ≥ m, 64*(recordExponent a A * bits m^a + 1) ≤ s := by
  obtain ⟨N,h⟩ := dom (64*(recordExponent a A*2^a + 1)) a
  refine ⟨N+2,fun m hm s hs => ?_⟩
  have hp : 0 < (m.log2+1)^a := Nat.pow_pos (by omega)
  have le := Nat.pow_le_pow_left (bit_shift m (by omega)) a
  rw [Nat.mul_pow] at le
  apply Nat.le_trans _ (Nat.le_trans (h m (by omega)) hs)
  rw [Nat.mul_assoc,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.mul_le_mul_left _ le) hp)

/-- The exact-arity schedule depends only on the outer input length
and the fixed polynomial envelope. Unary tags fit for all large inputs. -/
def paddedLength (P : Bound) : Bound := (input+2)^(P.deg+1)

theorem padding_room (P : Bound) (a C : Nat) :
    ∃ N, ∀ m ≥ N, ∀ t ≤ C*bits ((paddedLength P).val m)^a,
      t + 2*P.val m + 2 ≤ (paddedLength P).val m := by
  obtain ⟨N,hN⟩ := dom (2*C*(factor (paddedLength P))^a*2^a) a
  refine ⟨N+4*P.coeff+2,fun m hm t ht => ?_⟩
  have ht' : 2*t ≤ m := by
    have l := log_transfer (paddedLength P) m _ (Nat.le_refl _)
    have g := Nat.le_trans l (Nat.mul_le_mul_left _ (bit_shift m (by omega)))
    apply Nat.le_trans (Nat.mul_le_mul_left 2 ht)
    rw [← Nat.mul_assoc]
    apply Nat.le_trans (Nat.mul_le_mul_left (2*C) (Nat.pow_le_pow_left g a))
    rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc,← Nat.mul_assoc]
    exact hN m (by omega)
  have h := Nat.mul_le_mul_left 2 (P.valid m)
  rw [← Nat.mul_assoc] at h
  change _ ≤ (m+2)^(P.deg+1)
  rw [Nat.pow_succ,Nat.mul_comm ((m+2)^P.deg) (m+2)]
  have pos : 0 < (m+2)^P.deg := Nat.pow_pos (by omega)
  have rest := Nat.le_mul_of_pos_right (m+2-2*P.coeff) pos
  rw [Nat.sub_mul] at rest
  omega

theorem threshold_schedule (P : Bound) (a C m : Nat) (g : Nat → Nat)
    (growth : ∀ n, g n ≤ C*bits n^a) :
    ∀ n ≤ P.val m, g n ≤ C*(factor P)^a * bits m^a := by
  intro n hn
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact Nat.le_trans (growth n) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (log_transfer P m n hn) _))

theorem polynomial_clock (a A B r n : Nat) (h : 1 ≤ a) :
    B * (n+2+clock a A n)^r ≤ clock a (B+(1+A)*r) n := by
  have bl : 0 < bits n := by unfold bits;omega
  have ep := Nat.pow_pos (n := a) bl
  have b : B ≤ 2^(B*bits n^a) := Nat.le_trans
    (Nat.le_of_lt (Nat.lt_two_pow_self (n := B)))
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ ep))
  have l : bits n ≤ bits n^a := by simpa using Nat.pow_le_pow_right bl h
  have m : n+2+clock a A n ≤ 2^((1+A)*bits n^a) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.pow_add]
    unfold clock
    have one : 1 ≤ 2^(A*bits n^a) := Nat.two_pow_pos _
    have lt := Nat.lt_of_lt_of_le (Nat.lt_log2_self (n := n+2)) (Nat.pow_le_pow_right (by decide) l)
    have u := Nat.mul_le_mul_right (2^(A*bits n^a)) lt
    rw [Nat.succ_mul] at u
    have v := Nat.le_mul_of_pos_right (n+2) one
    omega
  apply Nat.le_trans (Nat.mul_le_mul b (Nat.pow_le_pow_left m r))
  unfold clock
  rw [← Nat.pow_mul,← Nat.pow_add,Nat.add_mul B,Nat.mul_right_comm (1+A)]

  exact Nat.le_refl _

theorem eventual_records (a A : Nat) (ha : 1 ≤ a) :
    ∃ N, ∀ m ≥ N, ∀ s ≥ m, ∀ K ≤ k.val m, ∀ (replies : Nat → List (List Bool))
      {α β : Type} (parse : Nat → List Bool → Option α)
      (valid : Nat → α → Bool) (pack : α → β),
      (∀ i < K, ∃ n ≤ interfaceSize.val m, (serialize (replies i)).length ≤ clock a A n) →
      let f := fun i => (((replies i).filterMap (parse i)).filter (valid i)).map pack
      64*(((List.range K).flatMap f).length.log2 + 1) ≤ s := by
  obtain ⟨N,h⟩ := eventual_guard a A
  refine ⟨N,?_⟩
  intro m hm s hs K hk replies α β parse valid pack cost
  exact Nat.le_trans (Nat.mul_le_mul_left _ (serialized_records a A m K ha hk replies parse valid pack cost))
    (h m hm s hs)

end ProjectedCensusFV2Envelope
#print axioms ProjectedCensusFV2Envelope.degrees
#print axioms ProjectedCensusFV2Envelope.Bound.dyadic
#print axioms ProjectedCensusFV2Envelope.log_transfer
#print axioms ProjectedCensusFV2Envelope.clock_transfer
#print axioms ProjectedCensusFV2Envelope.clock_one
#print axioms ProjectedCensusFV2Envelope.reply_count
#print axioms ProjectedCensusFV2Envelope.retained
#print axioms ProjectedCensusFV2Envelope.records
#print axioms ProjectedCensusFV2Envelope.record_budget
#print axioms ProjectedCensusFV2Envelope.entry_roundtrip
#print axioms ProjectedCensusFV2Envelope.reply_roundtrip
#print axioms ProjectedCensusFV2Envelope.serialized_records
#print axioms ProjectedCensusFV2Envelope.bit_shift
#print axioms ProjectedCensusFV2Envelope.twice_le_exp
#print axioms ProjectedCensusFV2Envelope.power_dominated
#print axioms ProjectedCensusFV2Envelope.dom
#print axioms ProjectedCensusFV2Envelope.eventual_guard
#print axioms ProjectedCensusFV2Envelope.padding_room
#print axioms ProjectedCensusFV2Envelope.threshold_schedule
#print axioms ProjectedCensusFV2Envelope.polynomial_clock
#print axioms ProjectedCensusFV2Envelope.eventual_records
