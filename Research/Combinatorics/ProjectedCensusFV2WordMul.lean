module
public import Research.Combinatorics.ProjectedCensusFV2Word

@[expose] public section
namespace ProjectedCensusFV2WordMul

open ProjectedCensusFV2Word ProjectedCensusFV2RecursiveField

def parameter : (n : Nat) → Word n
  | 0 => (1 : ZMod 2)
  | n+1 => (wordZero n, parameter n)

theorem encode_parameter (n : Nat) :
    encode n (tower n).parameter = parameter n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (encode n (fieldZero n), encode n (tower n).parameter) = (wordZero n, parameter n)
    rw [encode_zero, ih]

def fieldMul (n : Nat) (x y : (tower n).Carrier) : (tower n).Carrier :=
  letI := (tower n).field
  x * y

/-- Share the real-coordinate product between both outputs. -/
def wordMul : (n : Nat) → Word n → Word n → Word n
  | 0, x, y => (show ZMod 2 from x) * (show ZMod 2 from y)
  | n+1, x, y =>
    let ac := wordMul n x.1 y.1
    let bd := wordMul n x.2 y.2
    let all := wordMul n (wordAdd n x.1 x.2) (wordAdd n y.1 y.2)
    (wordAdd n ac (wordMul n (parameter n) bd), wordAdd n all ac)

theorem cross {F : Type} [Field F] (two : (1 : F) + 1 = 0) (a b c d : F) :
    a*d + b*c + b*d = (a+b)*(c+d) + a*c := by
  have h : a*c + a*c = 0 := by
    simpa only [add_mul, one_mul, zero_mul] using congrArg (fun t => t * (a*c)) two
  rw [add_mul, mul_add, mul_add]
  calc
    _ = a*d + b*c + b*d + (a*c + a*c) := by rw [h, add_zero]
    _ = _ := by ac_rfl

theorem encode_mul (n : Nat) (x y : (tower n).Carrier) :
    encode n (fieldMul n x y) = wordMul n (encode n x) (encode n y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    let _ := (tower n).field
    change (encode n (x.re*y.re + (tower n).parameter*x.im*y.im),
      encode n (x.re*y.im + x.im*y.re + x.im*y.im)) =
      wordMul (n+1) (encode (n+1) x) (encode (n+1) y)
    rw [mul_assoc, cross (tower n).characteristicTwo]
    change (encode n (fieldAdd n (fieldMul n x.re y.re)
      (fieldMul n (tower n).parameter (fieldMul n x.im y.im))),
      encode n (fieldAdd n (fieldMul n (fieldAdd n x.re x.im) (fieldAdd n y.re y.im))
        (fieldMul n x.re y.re))) = _
    simp only [encode_add, ih, encode_parameter]
    rfl

theorem decode_mul (n : Nat) (x y : Word n) :
    decode n (wordMul n x y) = fieldMul n (decode n x) (decode n y) := by
  apply encode_injective n
  rw [encode_decode, encode_mul, encode_decode, encode_decode]

/-- Boolean gate count with shared wires and constants. Four lower products
and four half-width XOR vectors are used at a successor node. -/
def gates : Nat → Nat
  | 0 => 1
  | n+1 => 4 * gates n + 4 * width n

theorem gates_exact (n : Nat) :
    gates n + 2 * width n = 3 * width n ^ 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gates, width, ← Nat.two_mul, Nat.mul_pow]
    omega

theorem gates_bound (n : Nat) : gates n ≤ 3 * width n ^ 2 :=
  (Nat.le_add_right _ _).trans (gates_exact n).le

end ProjectedCensusFV2WordMul

#print axioms ProjectedCensusFV2WordMul.parameter
#print axioms ProjectedCensusFV2WordMul.encode_parameter
#print axioms ProjectedCensusFV2WordMul.fieldMul
#print axioms ProjectedCensusFV2WordMul.wordMul
#print axioms ProjectedCensusFV2WordMul.cross
#print axioms ProjectedCensusFV2WordMul.encode_mul
#print axioms ProjectedCensusFV2WordMul.decode_mul
#print axioms ProjectedCensusFV2WordMul.gates
#print axioms ProjectedCensusFV2WordMul.gates_exact
#print axioms ProjectedCensusFV2WordMul.gates_bound
