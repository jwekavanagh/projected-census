module
public import Research.Combinatorics.ProjectedCensusFV2Choice

/-! Theorem 2.3 and Corollary 2.5 use a single fixed machine for each
transformation. The truth-table rule is total even on wrong answer lengths. -/
@[expose] public section
namespace ProjectedCensusFV2TruthTable
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer ProjectedCensusFV2Envelope
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2Selector ProjectedCensusFV2Choice
open ProjectedCensusFV2Masks (SAT)

def constant (b : Cell) : FunctionOnBits := scan (fun (_ : Unit) _ => ((),none)) (fun _ => b) ()

theorem constant_eq (b : Cell) (x : Word) : constant b x = b.toList := by
  induction x with
  | nil => rfl
  | cons a x ih => exact ih

theorem constant_time (b : Cell) : Time 1 (fun _ => b.toList) := by
  rw [show (fun _ : Word => b.toList) = constant b from funext fun x => (constant_eq b x).symm]
  exact ProjectedCensusFV2Stream.linear _ _ _ [()] (by simp)

def send : Fin 3 → Bool → Fin 3 × Cell
  | 0,b => (if b then 1 else 2,some b)
  | 1,b => (0,some b)
  | _,_ => (2,none)

def pack := scan send (fun _ => some false)

theorem ended (x : Word) : pack 2 x = [false] := by
  induction x with
  | nil => rfl
  | cons a x ih => exact ih

theorem pack_eq (x y : Word) : pack 0 (entry x ++ y) = entry x ++ [false] := by
  induction x with
  | nil => exact congrArg (List.cons false) (ended y)
  | cons a x ih => exact congrArg (fun u => true::a::u) ih

theorem query_time : Time 1 (fun x : Word => serialize [x]) := by
  have h : Time 1 (pack 0) :=
    ProjectedCensusFV2Stream.linear _ _ _ [0,1,2] (by intro i; fin_cases i <;> decide)
  have u := sequential 1 le_rfl _ _ ProjectedCensusFV2Duplicate.linear h
  have v := ProjectedCensusFV2Duplicate.retain _ (constant_time (some true))
  have t := sequential 1 le_rfl _ _ u v
  simpa only [Function.comp_def,ProjectedCensusFV2Duplicate.pair,pack_eq,
    Option.toList_some,List.singleton_append,serialize] using t

def firstBit := scan (fun (seen : Bool) b => (true,if seen then none else some b))
  (fun seen => if seen then none else some false)

theorem first_eq (x : Word) : firstBit false x = [x.headD false] := by
  have skip (y : Word) : firstBit true y = [] := by
    induction y with
    | nil => rfl
    | cons b y ih => exact ih
  cases x with
  | nil => rfl
  | cons a x => exact congrArg (List.cons a) (skip x)

theorem rule_time : PolyBinary (fun _ ys => [ys.headD false]) := by
  have h : Time 1 (firstBit false) :=
    ProjectedCensusFV2Stream.linear _ _ _ [false,true] (by intro b; cases b <;> decide)
  have u := ProjectedCensusFV2Carry.poly _ (constant_time none)
  refine ⟨_,sequential 1 le_rfl _ _ u h,fun x y => ?_⟩
  rw [Function.comp_apply,ProjectedCensusFV2Carry.pair]
  exact first_eq y

def TruthTable (L A : Language) :=
  ∃ r : Reduction Word Word,
    Time 1 (fun x => serialize (r.queries x)) ∧
    PolyBinary (fun x ys => [r.rule x ys]) ∧
    ∀ a : Word → Bool, (∀ x, a x = true ↔ A x) →
      ∀ x, evaluate r a x = true ↔ L x

theorem reflexive (A : Language) : TruthTable A A :=
  ⟨identityReduction Word,query_time,rule_time,fun a ha x => by rw [identity_spec,ha]⟩

theorem corollary (h : P = NP) : ∃ A, Selective A ∧ TruthTable SAT A :=
  ⟨SAT,from_decision _ (ProjectedCensusFV2SATinNP.decision h),reflexive _⟩

theorem query_bound (r : Reduction Word Word) (h : Time 1 (fun x => serialize (r.queries x))) :
    ∃ b, ∀ x, (r.queries x).length ≤ (x.length+2)^b := by
  obtain ⟨B,d,q,k,M,hM⟩ := (polynomial _).mp h
  refine ⟨B+d,fun x => ?_⟩
  apply (reply_count _).trans
  have e := (hM x).2
  dsimp only at e
  rw [← e,pow_add]
  apply (ProjectedCensusFV2Composition.length _ _ _).trans
  exact Nat.mul_le_mul_right _ ((Nat.lt_two_pow_self (n := B)).le.trans
    (Nat.pow_le_pow_left (by omega) _))

theorem reconstruction (A : Language) (hs : Selective A) (ht : TruthTable SAT A) :
    ∃ (r : Reduction Word Word) (sel : Word → Word → Word) (b : ℕ),
      PolyBinary sel ∧ Selects A sel ∧
      Time 1 (fun x => serialize (r.queries x)) ∧ PolyBinary (fun x ys => [r.rule x ys]) ∧
      ProjectedCensusFV2DirectBounds.VerifiedSearch (ProjectedCensusFV2Transfer.enumerator r sel b) := by
  classical
  obtain ⟨sel,ts,good⟩ := hs
  obtain ⟨r,tq,tr,hr⟩ := ht
  obtain ⟨b,cost⟩ := query_bound _ tq
  have ok := ProjectedCensusFV2Transfer.exclusion r sel b A good
    (hr (fun y => decide (A y)) (fun y => by simp)) cost
  refine ⟨r,sel,b,ts,good,tq,tr,?_⟩
  apply ProjectedCensusFV2DirectBounds.threshold _ (fun H => schedule H b)
    ((b+3)*(b+2)) 1 le_rfl _ ok
  intro n
  rw [pow_one,Nat.mul_comm]
  exact logarithmic n b

end ProjectedCensusFV2TruthTable

#print axioms ProjectedCensusFV2TruthTable.constant
#print axioms ProjectedCensusFV2TruthTable.constant_eq
#print axioms ProjectedCensusFV2TruthTable.constant_time
#print axioms ProjectedCensusFV2TruthTable.send
#print axioms ProjectedCensusFV2TruthTable.pack
#print axioms ProjectedCensusFV2TruthTable.ended
#print axioms ProjectedCensusFV2TruthTable.pack_eq
#print axioms ProjectedCensusFV2TruthTable.query_time
#print axioms ProjectedCensusFV2TruthTable.firstBit
#print axioms ProjectedCensusFV2TruthTable.first_eq
#print axioms ProjectedCensusFV2TruthTable.rule_time
#print axioms ProjectedCensusFV2TruthTable.TruthTable
#print axioms ProjectedCensusFV2TruthTable.reflexive
#print axioms ProjectedCensusFV2TruthTable.corollary
#print axioms ProjectedCensusFV2TruthTable.query_bound
#print axioms ProjectedCensusFV2TruthTable.reconstruction
