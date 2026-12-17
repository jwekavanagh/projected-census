module
public import Research.Combinatorics.ProjectedCensusFV2Composition
public import Research.Combinatorics.ProjectedCensusFV2Charges

/-! A fixed transducer, chosen before any input length. The a=1 clock
is interconvertible with an ordinary polynomial bound. -/
@[expose] public section
namespace ProjectedCensusFV2Time
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Envelope
open ProjectedCensusFV2Charges (plus power dyadic)
open ProjectedCensusFV2Composition (compose length)
open ProjectedCensusFV2Splice (chain)

abbrev FunctionOnBits := Word → Word
abbrev Language := Word → Prop

def Within (t : ℕ → ℕ) (f : FunctionOnBits) :=
  ∃ q k, ∃ M : Table q k, ∀ x, Halted M (t x.length) x ∧ result M (t x.length) x = f x

def Time (a : ℕ) (f : FunctionOnBits) := ∃ A, Within (clock a A) f

def Decides (D : FunctionOnBits) (L : Language) :=
  ∀ x, ∃ b : Bool, D x = [b] ∧ (b = true ↔ L x)

def DTime (a : ℕ) (L : Language) := ∃ D, Time a D ∧ Decides D L

def P (L : Language) := DTime 1 L

def NP (L : Language) :=
  ∃ d : ℕ, ∃ V : FunctionOnBits, Time 1 V ∧
    ∀ x, L x ↔ ∃ y : Word, y.length ≤ (x.length+2)^d ∧ V (entry x ++ y) = [true]

def Reduces (L S : Language) :=
  ∃ f, Time 1 f ∧ ∀ x, L x ↔ S (f x)

theorem enlarge (t u : ℕ → ℕ) (f : FunctionOnBits) (h : Within t f)
    (le : ∀ n, t n ≤ u n) : Within u f := by
  obtain ⟨q,k,M,hM⟩ := h
  refine ⟨q,k,M,fun x => ?_⟩
  obtain ⟨stop,e⟩ := stable M _ _ _ (hM x).1 (le x.length)
  exact ⟨stop,e.trans (hM x).2⟩

theorem polynomial (f : FunctionOnBits) :
    Time 1 f ↔ ∃ B d : ℕ, Within (fun n => B*(n+2)^d) f := by
  constructor
  · rintro ⟨A,h⟩
    exact ⟨2^A,A,enlarge _ _ _ h (fun n => by simpa [mul_pow] using clock_one A n)⟩
  · rintro ⟨B,d,h⟩
    let p : Bound := num B * (input+2)^d
    exact ⟨power p,enlarge _ _ _ h (fun n => dyadic p n 1 le_rfl)⟩

theorem sequential (a : ℕ) (ha : 1 ≤ a) (f g : FunctionOnBits)
    (hf : Time 1 f) (hg : Time a g) : Time a (g ∘ f) := by
  obtain ⟨B,d,q,k,M,hM⟩ := (polynomial f).mp hf
  obtain ⟨A,r,l,N,hN⟩ := hg
  let p : Bound := num B*(input+2)^d
  let H := power (2*p+2)
  let V := exponent a A p
  refine ⟨H+V+1,_,_,chain M N,fun x => ?_⟩
  have e : result M (p.val x.length) x = f x := (hM x).2
  obtain ⟨gstop,ge⟩ := hN (result M (p.val x.length) x)
  have le := length M (p.val x.length) x
  have t := clock_transfer a A p _ _ le
  have cost : p.val x.length+1+(result M (p.val x.length) x).length+1 ≤
      clock a H x.length :=
    le_trans (by change _ ≤ 2*p.val x.length+2; omega) (dyadic (2*p+2) x.length a ha)
  obtain ⟨stop,out⟩ := compose M N x _ _ (hM x).1 gstop _
    ((Nat.add_le_add cost t).trans (plus a H V x.length))
  exact ⟨stop,out.trans (ge.trans (congrArg g e))⟩

theorem transfer (a : ℕ) (ha : 1 ≤ a) (L S : Language) (red : Reduces L S)
    (h : DTime a S) : DTime a L := by
  obtain ⟨f,hf,eq⟩ := red
  obtain ⟨g,hg,ok⟩ := h
  refine ⟨g ∘ f,sequential a ha _ _ hf hg,fun x => ?_⟩
  obtain ⟨b,e,hb⟩ := ok (f x)
  exact ⟨b,e,hb.trans (eq x).symm⟩

end ProjectedCensusFV2Time

#print axioms ProjectedCensusFV2Time.Within
#print axioms ProjectedCensusFV2Time.Time
#print axioms ProjectedCensusFV2Time.Decides
#print axioms ProjectedCensusFV2Time.DTime
#print axioms ProjectedCensusFV2Time.P
#print axioms ProjectedCensusFV2Time.NP
#print axioms ProjectedCensusFV2Time.Reduces
#print axioms ProjectedCensusFV2Time.enlarge
#print axioms ProjectedCensusFV2Time.polynomial
#print axioms ProjectedCensusFV2Time.sequential
#print axioms ProjectedCensusFV2Time.transfer
