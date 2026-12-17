module
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ProjectedCensusFV2Quadratic

variable {F : Type} [Field F]

abbrev Pair (F : Type) := F × F

def qzero : Pair F := (0, 0)

def qone : Pair F := (1, 0)

def qadd (x y : Pair F) : Pair F :=
  (x.1 + y.1, x.2 + y.2)

def qmul (a : F) (x y : Pair F) : Pair F :=
  (x.1 * y.1 + a * x.2 * y.2,
   x.1 * y.2 + x.2 * y.1 + x.2 * y.2)

def conjugate (x : Pair F) : Pair F :=
  (x.1 + x.2, x.2)

def qnorm (a : F) (x : Pair F) : F :=
  x.1 ^ 2 + x.1 * x.2 + a * x.2 ^ 2

def qinv (a : F) (x : Pair F) : Pair F :=
  ((x.1 + x.2) / qnorm a x,
   x.2 / qnorm a x)

theorem add_zero (x : Pair F) :
    qadd x qzero = x := by
  apply Prod.ext
  · simp [qadd, qzero]
  · simp [qadd, qzero]

theorem add_comm (x y : Pair F) :
    qadd x y = qadd y x := by
  apply Prod.ext
  · simp [qadd, _root_.add_comm]
  · simp [qadd, _root_.add_comm]

theorem add_assoc (x y z : Pair F) :
    qadd (qadd x y) z = qadd x (qadd y z) := by
  apply Prod.ext
  · simp [qadd, _root_.add_assoc]
  · simp [qadd, _root_.add_assoc]

theorem char_two_add (h : (1 : F) + 1 = 0) (x : F) :
    x + x = 0 := by
  calc
    x + x = (1 + 1) * x := by ring
    _ = 0 := by rw [h, zero_mul]

theorem add_self (h : (1 : F) + 1 = 0) (x : Pair F) :
    qadd x x = qzero := by
  apply Prod.ext
  · exact char_two_add h x.1
  · exact char_two_add h x.2

theorem mul_one (a : F) (x : Pair F) :
    qmul a x qone = x := by
  apply Prod.ext
  · simp [qmul, qone]
  · simp [qmul, qone]

theorem mul_zero (a : F) (x : Pair F) :
    qmul a x qzero = qzero := by
  apply Prod.ext
  · simp [qmul, qzero]
  · simp [qmul, qzero]

theorem mul_comm (a : F) (x y : Pair F) :
    qmul a x y = qmul a y x := by
  apply Prod.ext
  · simp only [qmul]
    ring
  · simp only [qmul]
    ring

theorem mul_assoc (a : F) (x y z : Pair F) :
    qmul a (qmul a x y) z =
      qmul a x (qmul a y z) := by
  apply Prod.ext
  · simp only [qmul]
    ring
  · simp only [qmul]
    ring

theorem mul_add (a : F) (x y z : Pair F) :
    qmul a x (qadd y z) =
      qadd (qmul a x y) (qmul a x z) := by
  apply Prod.ext
  · simp only [qmul, qadd]
    ring
  · simp only [qmul, qadd]
    ring

theorem conjugate_involutive
    (h : (1 : F) + 1 = 0) (x : Pair F) :
    conjugate (conjugate x) = x := by
  apply Prod.ext
  · change (x.1 + x.2) + x.2 = x.1
    rw [_root_.add_assoc, char_two_add h x.2, _root_.add_zero]
  · rfl

theorem conjugate_product
    (h : (1 : F) + 1 = 0) (a : F) (x : Pair F) :
    qmul a x (conjugate x) = (qnorm a x, 0) := by
  apply Prod.ext
  · simp only [qmul, conjugate, qnorm]
    ring
  · change
      x.1 * x.2 + x.2 * (x.1 + x.2) +
        x.2 * x.2 = 0
    calc
      _ = (x.1 * x.2 + x.2 * x.2) +
          (x.1 * x.2 + x.2 * x.2) := by ring
      _ = 0 := char_two_add h _

theorem norm_ne_zero
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x : Pair F)
    (hx : x ≠ qzero) :
    qnorm a x ≠ 0 := by
  intro hn
  by_cases hv : x.2 = 0
  · have hu2 : x.1 ^ 2 = 0 := by
      simpa [qnorm, hv] using hn
    have hu : x.1 = 0 := by
      by_contra hu
      exact (pow_ne_zero 2 hu) hu2
    apply hx
    exact Prod.ext hu hv
  · have ha :
        x.1 ^ 2 + x.1 * x.2 =
          a * x.2 ^ 2 := by
      calc
        x.1 ^ 2 + x.1 * x.2 =
            (x.1 ^ 2 + x.1 * x.2 + a * x.2 ^ 2) +
              a * x.2 ^ 2 := by
                rw [_root_.add_assoc,
                    char_two_add h (a * x.2 ^ 2),
                    _root_.add_zero]
        _ = a * x.2 ^ 2 := by
          change qnorm a x + a * x.2 ^ 2 = _
          rw [hn, zero_add]
    apply outside (x.1 / x.2)
    calc
      (x.1 / x.2) ^ 2 + x.1 / x.2 =
          (x.1 ^ 2 + x.1 * x.2) / x.2 ^ 2 := by
            field_simp [hv] <;> ring
      _ = a := by
        rw [ha]
        field_simp [hv]

theorem inverse_correct
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x : Pair F)
    (hx : x ≠ qzero) :
    qmul a x (qinv a x) = qone := by
  have hn := norm_ne_zero h a outside x hx
  have hc := conjugate_product h a x
  have hc1 := congrArg Prod.fst hc
  have hc2 := congrArg Prod.snd hc
  apply Prod.ext
  · change
      x.1 * ((x.1 + x.2) / qnorm a x) +
        a * x.2 * (x.2 / qnorm a x) = 1
    calc
      _ = (x.1 * (x.1 + x.2) +
          a * x.2 * x.2) / qnorm a x := by
            ring
      _ = qnorm a x / qnorm a x := by
        change
          (qmul a x (conjugate x)).1 / qnorm a x =
            qnorm a x / qnorm a x
        rw [hc1]
      _ = 1 := div_self hn
  · change
      x.1 * (x.2 / qnorm a x) +
        x.2 * ((x.1 + x.2) / qnorm a x) +
        x.2 * (x.2 / qnorm a x) = 0
    calc
      _ = (x.1 * x.2 + x.2 * (x.1 + x.2) +
          x.2 * x.2) / qnorm a x := by ring
      _ = 0 := by
        change
          (qmul a x (conjugate x)).2 / qnorm a x = 0
        rw [hc2, zero_div]

theorem inverse_correct_left
    (h : (1 : F) + 1 = 0)
    (a : F)
    (outside : ∀ t : F, t ^ 2 + t ≠ a)
    (x : Pair F)
    (hx : x ≠ qzero) :
    qmul a (qinv a x) x = qone := by
  rw [mul_comm]
  exact inverse_correct h a outside x hx

theorem zero_ne_one :
    (qzero : Pair F) ≠ qone := by
  intro h
  have h1 := congrArg Prod.fst h
  exact (_root_.zero_ne_one : (0 : F) ≠ 1) h1

theorem generator_relation
    (a : F) :
    qadd (qmul a (0, 1) (0, 1)) (0, 1) =
      (a, (1 : F) + 1) := by
  apply Prod.ext
  · simp [qadd, qmul]
  · simp [qadd, qmul]

theorem generator_relation_char_two
    (h : (1 : F) + 1 = 0) (a : F) :
    qadd (qmul a (0, 1) (0, 1)) (0, 1) =
      (a, 0) := by
  rw [generator_relation, h]

theorem extension_card [Fintype F] :
    Fintype.card (Pair F) = Fintype.card F ^ 2 := by
  rw [Fintype.card_prod, pow_two]

end ProjectedCensusFV2Quadratic

#print axioms ProjectedCensusFV2Quadratic.add_zero
#print axioms ProjectedCensusFV2Quadratic.add_comm
#print axioms ProjectedCensusFV2Quadratic.add_assoc
#print axioms ProjectedCensusFV2Quadratic.char_two_add
#print axioms ProjectedCensusFV2Quadratic.add_self
#print axioms ProjectedCensusFV2Quadratic.mul_one
#print axioms ProjectedCensusFV2Quadratic.mul_zero
#print axioms ProjectedCensusFV2Quadratic.mul_comm
#print axioms ProjectedCensusFV2Quadratic.mul_assoc
#print axioms ProjectedCensusFV2Quadratic.mul_add
#print axioms ProjectedCensusFV2Quadratic.conjugate_involutive
#print axioms ProjectedCensusFV2Quadratic.conjugate_product
#print axioms ProjectedCensusFV2Quadratic.norm_ne_zero
#print axioms ProjectedCensusFV2Quadratic.inverse_correct
#print axioms ProjectedCensusFV2Quadratic.inverse_correct_left
#print axioms ProjectedCensusFV2Quadratic.zero_ne_one
#print axioms ProjectedCensusFV2Quadratic.generator_relation
#print axioms ProjectedCensusFV2Quadratic.generator_relation_char_two
#print axioms ProjectedCensusFV2Quadratic.extension_card
