import Research.Combinatorics.ProjectedCensusFV2Span
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

namespace ProjectedCensusFV2Tower
open Research.ProjectedCensus.BinaryLinear (Vec)
open ProjectedCensusFV2Span (zeroV xorV)
open ProjectedCensusFV2Field (artin)

-- Concrete coefficient operations; the coefficient is an explicit input.
def pairAdd {K : Type*} [Add K] (x y : K × K) : K × K :=
  (x.1 + y.1, x.2 + y.2)

def pairMul {K : Type*} [Add K] [Mul K] (c : K) (x y : K × K) : K × K :=
  let be := x.2 * y.2
  (x.1 * y.1 + c * be, x.1 * y.2 + x.2 * y.1 + be)

section Semantics
variable {K L : Type*} [Field K] [Field L]

def pairEval (f : K →+* L) (t : L) (x : K × K) : L :=
  f x.1 + f x.2 * t

theorem eval_add (f : K →+* L) (t : L) (x y : K × K) :
    pairEval f t (pairAdd x y) = pairEval f t x + pairEval f t y := by
  simp only [pairEval, pairAdd, map_add]
  ring

theorem eval_mul (f : K →+* L) (t : L) (c : K)
    (hr : t * t = t + f c) (x y : K × K) :
    pairEval f t (pairMul c x y) = pairEval f t x * pairEval f t y := by
  simp only [pairEval, pairMul, map_add, map_mul]
  linear_combination -(f x.2 * f y.2) * hr

theorem root_outside (f : K →+* L) (t : L) (c : K)
    (h2 : (1 : K) + 1 = 0) (hr : t * t = t + f c)
    (hc : ∀ a : K, artin a ≠ c) : ∀ a : K, f a ≠ t := by
  have h2L : (1 : L) + 1 = 0 := by simpa using congrArg f h2
  intro a ha
  apply hc a
  apply f.injective
  simp only [artin, map_add, map_pow, ha]
  linear_combination hr + t * h2L

theorem eval_injective (f : K →+* L) (t : L) (hout : ∀ a : K, f a ≠ t) :
    Function.Injective (pairEval f t) := by
  intro x y h
  change f x.1 + f x.2 * t = f y.1 + f y.2 * t at h
  by_cases hb : x.2 = y.2
  · apply Prod.ext _ hb
    apply f.injective
    rw [hb] at h
    exact add_right_cancel h
  · exfalso
    have hd : x.2 - y.2 ≠ 0 := sub_ne_zero.mpr hb
    have hd' : f (x.2 - y.2) ≠ 0 := by
      intro hz
      apply hd
      apply f.injective
      simpa using hz
    have he : f (x.2 - y.2) * t = f (y.1 - x.1) := by
      simp only [map_sub]
      linear_combination h
    have hq : f ((y.1 - x.1) / (x.2 - y.2)) * f (x.2 - y.2) = f (y.1 - x.1) := by
      rw [← map_mul, div_mul_cancel₀ _ hd]
    have hz : (f ((y.1 - x.1) / (x.2 - y.2)) - t) * f (x.2 - y.2) = 0 := by
      linear_combination hq - he
    exact hout _ (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hd'))

theorem eval_injective_of_outside (f : K →+* L) (t : L) (c : K)
    (h2 : (1 : K) + 1 = 0) (hr : t * t = t + f c)
    (hc : ∀ a : K, artin a ≠ c) : Function.Injective (pairEval f t) :=
  eval_injective f t (root_outside f t c h2 hr hc)
end Semantics

-- Fixed-width binary concatenation, independent of any field implementation.
def leftIndex {n : Nat} (i : Fin n) : Fin (n+n) := ⟨i.val, by have hi := i.isLt; omega⟩
def rightIndex {n : Nat} (i : Fin n) : Fin (n+n) := ⟨n+i.val, by have hi := i.isLt; omega⟩

def pack {n : Nat} (x y : Vec n) : Vec (n+n) := fun i =>
  if h : i.val < n then x ⟨i.val,h⟩
  else y ⟨i.val-n, by have hi := i.isLt; omega⟩

theorem pack_left {n : Nat} (x y : Vec n) (i : Fin n) :
    pack x y (leftIndex i) = x i := by
  simp [pack, leftIndex, i.isLt]

theorem pack_right {n : Nat} (x y : Vec n) (i : Fin n) :
    pack x y (rightIndex i) = y i := by
  have h : ¬ n + i.val < n := by omega
  simp [pack, rightIndex, h]

theorem pack_injective {n : Nat} {x y u v : Vec n}
    (h : pack x y = pack u v) : x = u ∧ y = v := by
  constructor
  · funext i
    have hi := congrFun h (leftIndex i)
    simpa only [pack_left] using hi
  · funext i
    have hi := congrFun h (rightIndex i)
    simpa only [pack_right] using hi

theorem pack_xor {n : Nat} (x y u v : Vec n) :
    pack (xorV x u) (xorV y v) = xorV (pack x y) (pack u v) := by
  funext i
  by_cases h : i.val < n <;> simp [pack, xorV, h]

theorem pack_zero (n : Nat) : pack (zeroV : Vec n) zeroV = zeroV := by
  funext i
  by_cases h : i.val < n <;> simp [pack, zeroV, h]

theorem pack_split {n : Nat} (v : Vec (n+n)) :
    pack (fun i => v (leftIndex i)) (fun i => v (rightIndex i)) = v := by
  funext i
  by_cases h : i.val < n
  · simp only [pack, dif_pos h]
    have hi : leftIndex (⟨i.val,h⟩ : Fin n) = i := by
      apply Fin.ext
      rfl
    rw [hi]
  · simp only [pack, dif_neg h]
    have hi : rightIndex (⟨i.val-n, by have hi := i.isLt; omega⟩ : Fin n) = i := by
      apply Fin.ext
      change n + (i.val - n) = i.val
      omega
    rw [hi]

-- Recursive, executable coefficient pairs with explicit extension parameters.
-- No claim that arbitrary parameters define fields.
def Word : Nat → Type
  | 0 => Bool
  | n+1 => Word n × Word n

def Config : Nat → Type
  | 0 => Unit
  | n+1 => Config n × Word n

def width : Nat → Nat
  | 0 => 1
  | n+1 => width n + width n

def wzero : (n : Nat) → Word n
  | 0 => false
  | n+1 => (wzero n, wzero n)

def wone : (n : Nat) → Word n
  | 0 => true
  | n+1 => (wone n, wzero n)

private def baseXor (x y : Bool) : Bool := x != y

def wadd : (n : Nat) → Word n → Word n → Word n
  | 0, x, y => baseXor x y
  | n+1, x, y => (wadd n x.1 y.1, wadd n x.2 y.2)

def wmul : (n : Nat) → Config n → Word n → Word n → Word n
  | 0, _, x, y => x && y
  | n+1, p, x, y =>
    let be := wmul n p.1 x.2 y.2
    (wadd n (wmul n p.1 x.1 y.1) (wmul n p.1 p.2 be),
      wadd n (wadd n (wmul n p.1 x.1 y.2) (wmul n p.1 x.2 y.1)) be)

def bits : (n : Nat) → Word n → Vec (width n)
  | 0, x => fun _ => x
  | n+1, x => pack (bits n x.1) (bits n x.2)

theorem width_eq_pow (n : Nat) : width n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [width, ih, pow_succ]; omega

theorem bits_injective (n : Nat) : Function.Injective (bits n) := by
  induction n with
  | zero =>
    intro x y h
    exact congrFun h (0 : Fin 1)
  | succ n ih =>
    intro x y h
    change pack (bits n x.1) (bits n x.2) = pack (bits n y.1) (bits n y.2) at h
    exact Prod.ext (ih (pack_injective h).1) (ih (pack_injective h).2)

theorem bits_surjective (n : Nat) : Function.Surjective (bits n) := by
  induction n with
  | zero =>
    intro v
    refine ⟨v (0 : Fin 1), ?_⟩
    funext i
    have h : i = (0 : Fin 1) := @Subsingleton.elim (Fin 1) inferInstance i (0 : Fin 1)
    subst i
    rfl
  | succ n ih =>
    intro v
    obtain ⟨x,hx⟩ := ih (fun i => v (leftIndex i))
    obtain ⟨y,hy⟩ := ih (fun i => v (rightIndex i))
    refine ⟨(x,y), ?_⟩
    change pack (bits n x) (bits n y) = v
    rw [hx,hy]
    exact pack_split v

theorem bits_zero (n : Nat) : bits n (wzero n) = zeroV := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pack (bits n (wzero n)) (bits n (wzero n)) = zeroV
    rw [ih]
    exact pack_zero (width n)

theorem bits_add (n : Nat) (x y : Word n) :
    bits n (wadd n x y) = xorV (bits n x) (bits n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change pack (bits n (wadd n x.1 y.1)) (bits n (wadd n x.2 y.2)) =
      xorV (pack (bits n x.1) (bits n x.2)) (pack (bits n y.1) (bits n y.2))
    rw [ih x.1 y.1, ih x.2 y.2]
    exact pack_xor _ _ _ _

-- A multiplication at one level is five lower-level multiplications.
-- This counts the syntactic multiplication tree only, not bit-machine time.
def mulLeaves : Nat → Nat
  | 0 => 1
  | n+1 => 5 * mulLeaves n

theorem mulLeaves_eq (n : Nat) : mulLeaves n = 5^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 5 * mulLeaves n = 5^(n+1)
    rw [ih, pow_succ, Nat.mul_comm]

theorem mulLeaves_bound (n : Nat) : mulLeaves n ≤ width n ^ 3 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change 5 * mulLeaves n ≤ (width n + width n)^3
    calc
      5 * mulLeaves n ≤ 5 * width n ^ 3 := Nat.mul_le_mul_left 5 ih
      _ ≤ 8 * width n ^ 3 := Nat.mul_le_mul_right _ (by decide : 5 ≤ 8)
      _ = (width n + width n)^3 := by ring

-- Transport the actual recursive arithmetic into coefficient-pair arithmetic.
-- The lower-level interpretation is an explicit premise.
def wordPair {K : Type*} {n : Nat} (e : Word n → K) (x : Word (n+1)) : K × K :=
  (e x.1, e x.2)

theorem wordPair_add {K : Type*} [Add K] (n : Nat) (e : Word n → K)
    (ha : ∀ x y, e (wadd n x y) = e x + e y) (x y : Word (n+1)) :
    wordPair e (wadd (n+1) x y) = pairAdd (wordPair e x) (wordPair e y) := by
  change (e (wadd n x.1 y.1), e (wadd n x.2 y.2)) =
    (e x.1 + e y.1, e x.2 + e y.2)
  rw [ha, ha]

theorem wordPair_mul {K : Type*} [Add K] [Mul K] (n : Nat) (p : Config n) (c : Word n)
    (e : Word n → K)
    (ha : ∀ x y, e (wadd n x y) = e x + e y)
    (hm : ∀ x y, e (wmul n p x y) = e x * e y) (x y : Word (n+1)) :
    wordPair e (wmul (n+1) (p,c) x y) = pairMul (e c) (wordPair e x) (wordPair e y) := by
  change (e (wadd n (wmul n p x.1 y.1) (wmul n p c (wmul n p x.2 y.2))),
    e (wadd n (wadd n (wmul n p x.1 y.2) (wmul n p x.2 y.1)) (wmul n p x.2 y.2))) =
    (e x.1 * e y.1 + e c * (e x.2 * e y.2), e x.1 * e y.2 + e x.2 * e y.1 + e x.2 * e y.2)
  simp only [ha, hm]

end ProjectedCensusFV2Tower

#print axioms ProjectedCensusFV2Tower.eval_add
#print axioms ProjectedCensusFV2Tower.eval_mul
#print axioms ProjectedCensusFV2Tower.root_outside
#print axioms ProjectedCensusFV2Tower.eval_injective
#print axioms ProjectedCensusFV2Tower.eval_injective_of_outside
#print axioms ProjectedCensusFV2Tower.pack_left
#print axioms ProjectedCensusFV2Tower.pack_right
#print axioms ProjectedCensusFV2Tower.pack_injective
#print axioms ProjectedCensusFV2Tower.pack_xor
#print axioms ProjectedCensusFV2Tower.pack_zero
#print axioms ProjectedCensusFV2Tower.pack_split
#print axioms ProjectedCensusFV2Tower.width_eq_pow
#print axioms ProjectedCensusFV2Tower.bits_injective
#print axioms ProjectedCensusFV2Tower.bits_surjective
#print axioms ProjectedCensusFV2Tower.bits_zero
#print axioms ProjectedCensusFV2Tower.bits_add
#print axioms ProjectedCensusFV2Tower.mulLeaves_eq
#print axioms ProjectedCensusFV2Tower.mulLeaves_bound
#print axioms ProjectedCensusFV2Tower.wordPair_add
#print axioms ProjectedCensusFV2Tower.wordPair_mul
