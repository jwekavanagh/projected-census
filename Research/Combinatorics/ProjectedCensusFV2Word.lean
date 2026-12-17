module

public import Research.Combinatorics.ProjectedCensusFV2RecursiveField
public meta import Mathlib.Algebra.Field.ZMod
public meta import Mathlib.Data.ZMod.Basic
public meta import Research.Combinatorics.ProjectedCensusFV2RecursiveField

@[expose] public section

namespace ProjectedCensusFV2Word

open ProjectedCensusFV2RecursiveField
open ProjectedCensusFV2QuadraticField

def Word : Nat → Type
  | 0 => ZMod 2
  | n + 1 => Word n × Word n

def width : Nat → Nat
  | 0 => 1
  | n + 1 => width n + width n

def wordZero : (n : Nat) → Word n
  | 0 => (0 : ZMod 2)
  | n + 1 => (wordZero n, wordZero n)

def wordAdd : (n : Nat) → Word n → Word n → Word n
  | 0, x, y => (show ZMod 2 from x) + (show ZMod 2 from y)
  | n + 1, x, y =>
      (wordAdd n x.1 y.1, wordAdd n x.2 y.2)

def encode : (n : Nat) → (tower n).Carrier → Word n
  | 0, x => x
  | n + 1, x =>
      (encode n x.re, encode n x.im)

def decode : (n : Nat) → Word n → (tower n).Carrier
  | 0, x => x
  | n + 1, x =>
      ⟨decode n x.1, decode n x.2⟩

theorem decode_encode (n : Nat) :
    ∀ x : (tower n).Carrier,
      decode n (encode n x) = x := by
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      change
        (⟨decode n (encode n x.re),
          decode n (encode n x.im)⟩ :
          (tower (n + 1)).Carrier) = x
      rw [ih, ih]
      cases x
      rfl

theorem encode_decode (n : Nat) :
    ∀ x : Word n,
      encode n (decode n x) = x := by
  induction n with
  | zero =>
      intro x
      rfl
  | succ n ih =>
      intro x
      change
        (encode n (decode n x.1),
          encode n (decode n x.2)) = x
      rw [ih, ih]
      exact Prod.eta x

def wordEquiv (n : Nat) :
    (tower n).Carrier ≃ Word n where
  toFun := encode n
  invFun := decode n
  left_inv := decode_encode n
  right_inv := encode_decode n

theorem encode_injective (n : Nat) :
    Function.Injective (encode n) :=
  (wordEquiv n).injective

theorem encode_surjective (n : Nat) :
    Function.Surjective (encode n) :=
  (wordEquiv n).surjective

theorem width_exact (n : Nat) :
    width n = (2 : Nat) ^ n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      change width n + width n = 2 ^ (n + 1)
      rw [ih, Nat.pow_succ, Nat.mul_two]

def fieldZero (n : Nat) : (tower n).Carrier :=
  letI : Field (tower n).Carrier := (tower n).field
  0

def fieldAdd (n : Nat)
    (x y : (tower n).Carrier) : (tower n).Carrier :=
  letI : Field (tower n).Carrier := (tower n).field
  x + y

theorem encode_zero (n : Nat) :
    encode n (fieldZero n) = wordZero n := by
  induction n with
  | zero =>
      rfl
  | succ n ih =>
      change
        (encode n (fieldZero n),
          encode n (fieldZero n)) =
        (wordZero n, wordZero n)
      rw [ih]

theorem encode_add (n : Nat) :
    ∀ x y : (tower n).Carrier,
      encode n (fieldAdd n x y) =
        wordAdd n (encode n x) (encode n y) := by
  induction n with
  | zero =>
      intro x y
      rfl
  | succ n ih =>
      intro x y
      change
        (encode n (fieldAdd n x.re y.re),
          encode n (fieldAdd n x.im y.im)) =
        (wordAdd n (encode n x.re) (encode n y.re),
          wordAdd n (encode n x.im) (encode n y.im))
      rw [ih, ih]

theorem decode_zero (n : Nat) :
    decode n (wordZero n) = fieldZero n := by
  rw [← encode_zero n]
  exact decode_encode n (fieldZero n)

theorem decode_add (n : Nat) (x y : Word n) :
    decode n (wordAdd n x y) =
      fieldAdd n (decode n x) (decode n y) := by
  apply encode_injective n
  rw [encode_decode, encode_add,
    encode_decode, encode_decode]

theorem representation_contract (n : Nat) :
    Function.Bijective (encode n) ∧
    width n = (2 : Nat) ^ n ∧
    encode n (fieldZero n) = wordZero n ∧
    (∀ x y : (tower n).Carrier,
      encode n (fieldAdd n x y) =
        wordAdd n (encode n x) (encode n y)) := by
  exact ⟨
    ⟨encode_injective n, encode_surjective n⟩,
    width_exact n,
    encode_zero n,
    encode_add n
  ⟩

end ProjectedCensusFV2Word

#print axioms ProjectedCensusFV2Word.Word
#print axioms ProjectedCensusFV2Word.width
#print axioms ProjectedCensusFV2Word.wordZero
#print axioms ProjectedCensusFV2Word.wordAdd
#print axioms ProjectedCensusFV2Word.encode
#print axioms ProjectedCensusFV2Word.decode
#print axioms ProjectedCensusFV2Word.decode_encode
#print axioms ProjectedCensusFV2Word.encode_decode
#print axioms ProjectedCensusFV2Word.wordEquiv
#print axioms ProjectedCensusFV2Word.encode_injective
#print axioms ProjectedCensusFV2Word.encode_surjective
#print axioms ProjectedCensusFV2Word.width_exact
#print axioms ProjectedCensusFV2Word.fieldZero
#print axioms ProjectedCensusFV2Word.fieldAdd
#print axioms ProjectedCensusFV2Word.encode_zero
#print axioms ProjectedCensusFV2Word.encode_add
#print axioms ProjectedCensusFV2Word.decode_zero
#print axioms ProjectedCensusFV2Word.decode_add
#print axioms ProjectedCensusFV2Word.representation_contract


-- Concrete execution tests; not additional registry records.

open ProjectedCensusFV2Word

#eval
  let w : ZMod 2 := 1
  let result : ZMod 2 := encode 0 (decode 0 w)
  result.val == 1

#eval
  let w : Word 1 := ((1 : ZMod 2), (0 : ZMod 2))
  let result : ZMod 2 × ZMod 2 :=
    encode 1 (decode 1 w)
  result.1.val == 1 && result.2.val == 0

#eval
  let w : Word 2 :=
    (((1 : ZMod 2), (0 : ZMod 2)),
     ((0 : ZMod 2), (1 : ZMod 2)))
  let result :
      (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) :=
    encode 2 (decode 2 w)
  result.1.1.val == 1 &&
    result.1.2.val == 0 &&
    result.2.1.val == 0 &&
    result.2.2.val == 1

#eval
  let w : Word 1 := ((1 : ZMod 2), (1 : ZMod 2))
  let x := decode 1 w
  let result : ZMod 2 × ZMod 2 :=
    encode 1 (fieldAdd 1 x x)
  result.1.val == 0 && result.2.val == 0

#eval
  let result : ZMod 2 × ZMod 2 :=
    encode 1 (fieldZero 1)
  result.1.val == 0 && result.2.val == 0

#eval width 0 == 1
#eval width 1 == 2
#eval width 2 == 4
#eval width 3 == 8
