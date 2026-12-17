module
public import Init

/-! Bounds for LoopClock.cost on repeated doubling and Composition.compose
on polynomial processing after a quasipolynomial call. Substitute
L = ((n+2).log2+1)^a and A = the coefficient of the incoming clock. -/
@[expose] public section
namespace ProjectedCensusFV2PaddingCost

def bound (A c d : Nat) := c.log2+1+(A+2)*d

theorem poly {L : Nat} (pos : 0 < L) (A c d : Nat) :
    c * (2^(A*L)+2)^d ≤ 2^(bound A c d * L) := by
  rw [bound,Nat.add_mul,Nat.pow_add,Nat.mul_right_comm (A+2),Nat.pow_mul 2 ((A+2)*L)]
  apply Nat.mul_le_mul
  · exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ pos))
  · apply Nat.pow_le_pow_left
    have h : 0 < 2^(A*L) := Nat.pow_pos (by decide)
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show A*L+2 ≤ (A+2)*L by rw [Nat.add_mul]; omega))
    rw [Nat.pow_add]
    omega

theorem combine {L : Nat} (pos : 0 < L) (a b : Nat) :
    2^(a*L) + 2^(b*L) ≤ 2^((a+b+1)*L) := by
  have f := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show a*L ≤ (a+b)*L by rw [Nat.add_mul]; omega)
  have g := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show b*L ≤ (a+b)*L by rw [Nat.add_mul]; omega)
  apply Nat.le_trans (Nat.add_le_add f g)
  rw [← Nat.mul_two,← Nat.pow_succ,Nat.succ_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem transfer {L : Nat} (pos : 0 < L) (A c d : Nat) :
    2*2^(A*L)+2+c*(2^(A*L)+2)^d ≤ 2^((A+2+bound A c d+1)*L) := by
  apply Nat.le_trans _ (combine pos (A+2) (bound A c d))
  apply Nat.add_le_add _ (poly pos A c d)
  have h : 0 < 2^(A*L) := Nat.pow_pos (by decide)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show A*L+2 ≤ (A+2)*L by rw [Nat.add_mul]; omega))
  rw [Nat.pow_add]
  omega

theorem doubling {L : Nat} (pos : 0 < L) (A c d : Nat) :
    let k := A*L
    let B := 2^k
    let T := c*(B+2)^d
    k+1+k*(B+4*T+4)+(B+1) ≤ 2^((A+(A+bound A c d+1)+4)*L) := by
  intro k B T
  let e := A+bound A c d+1
  have h : B + T ≤ 2^(e*L) :=
    Nat.le_trans (Nat.add_le_add_left (poly pos A c d) B) (combine pos A (bound A c d))
  have p : 0 < B := Nat.pow_pos (by decide)
  have j : k ≤ B := Nat.le_of_lt (Nat.lt_two_pow_self)
  have g : k*(B+4*T+4) ≤ B*(8*2^(e*L)) := Nat.mul_le_mul j (by omega)
  have r : B ≤ B*2^(e*L) := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
  rw [Nat.mul_left_comm B 8] at g
  change _ ≤ 2^((A+e+4)*L)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (A+e)*L+4 ≤ (A+e+4)*L by rw [Nat.add_mul (A+e)]; omega))
  rw [Nat.pow_add,Nat.add_mul,Nat.pow_add]
  change _ ≤ B*2^(e*L)*16
  omega

end ProjectedCensusFV2PaddingCost

#print axioms ProjectedCensusFV2PaddingCost.bound
#print axioms ProjectedCensusFV2PaddingCost.poly
#print axioms ProjectedCensusFV2PaddingCost.combine
#print axioms ProjectedCensusFV2PaddingCost.transfer
#print axioms ProjectedCensusFV2PaddingCost.doubling
