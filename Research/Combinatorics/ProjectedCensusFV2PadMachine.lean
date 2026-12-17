module
public import Research.Combinatorics.ProjectedCensusFV2BitTab
public import Research.Combinatorics.ProjectedCensusFV2PaddingCost
public import Research.Combinatorics.ProjectedCensusFV2WidthScan

@[expose] public section
namespace ProjectedCensusFV2PadMachine
open ProjectedCensusFV2Time ProjectedCensusFV2Transducer ProjectedCensusFV2WireCodec
open ProjectedCensusFV2PolyLoop ProjectedCensusFV2PairPoly
open ProjectedCensusFV2Envelope (bits clock entry)
open ProjectedCensusFV2TupleClock (entry_length)
open ProjectedCensusFV2Splice (chain)
open ProjectedCensusFV2Composition (compose)
open ProjectedCensusFV2PaddingCost (transfer doubling bound)
open ProjectedCensusFV8C (encodeNat)

def stage (x : Word) : Nat → Word
  | 0 => entry x
  | j+1 => stage x j ++ stage x j

def rounds (a A : Nat) (x : Word) := A * bits x.length ^ a

def padded (a A : Nat) (x : Word) := stage x (rounds a A x)

theorem size (x : Word) (j : Nat) :
    (stage x j).length = (2*x.length+1)*2^j := by
  induction j with
  | zero => simp [stage,entry_length]
  | succ j ih => simp [stage,ih,Nat.pow_succ,Nat.mul_add,Nat.mul_two]

theorem limit (a A : Nat) (ha : 1 ≤ a) (x : Word) (j : Nat)
    (hj : j ≤ rounds a A x) : (stage x j).length ≤ clock a (A+2) x.length := by
  let L := bits x.length ^ a
  have h : x.length+2 < 2^L := Nat.lt_of_lt_of_le Nat.lt_log2_self
    (Nat.pow_le_pow_right (by decide) (show bits x.length ≤ L by
      simpa using Nat.pow_le_pow_right (show 0 < bits x.length by unfold bits; omega) ha))
  rw [size,clock,Nat.add_comm A,Nat.add_mul 2 A,Nat.pow_add]
  apply Nat.mul_le_mul _ (Nat.pow_le_pow_right (by decide) hj)
  change 2*x.length+1 ≤ 2^(2*L)
  have hp : 0 < L := Nat.pow_pos (by unfold bits; omega)
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show L+1 ≤ 2*L by omega))
  rw [Nat.pow_succ]
  omega

theorem startTime (a A : Nat) :
    Poly id (fun x : Word => encodeNat (rounds a A x) ++ stage x 0) := by
  have w := thenRun (ProjectedCensusFV2UnaryMath.length (id : Word → Word))
    (ProjectedCensusFV2WidthScan.width _)
  exact concat (ProjectedCensusFV2UnaryMath.mul (fun _ => A) _
    (constant _ _) (ProjectedCensusFV2UnaryMath.power _ w a)) (escape _)

theorem time (a A : Nat) (ha : 1 ≤ a) : Time a (padded a A) := by
  obtain ⟨p,q,k,M,hM⟩ := startTime a A
  obtain ⟨r,u,l,N,hN⟩ := concat (ident (id : Word → Word)) (ident id)
  let H := ProjectedCensusFV2Charges.power (2*p+2)
  let D := A+2
  let V := D+(D+bound D r.coeff r.deg+1)+4
  refine ⟨H+V+1,_,_,chain M (ProjectedCensusFV2Repeat.repeatTable N),fun x => ?_⟩
  let B := clock a D x.length
  let T := r.coeff*(B+2)^r.deg
  have h : Halted (ProjectedCensusFV2Repeat.repeatTable N) (clock a V x.length)
      (encodeNat (rounds a A x) ++ stage x 0) ∧
      result (ProjectedCensusFV2Repeat.repeatTable N) (clock a V x.length)
      (encodeNat (rounds a A x) ++ stage x 0) = padded a A x := by
    apply ProjectedCensusFV2LoopClock.loop N _ T B (stage x) (limit a A ha x)
    · intro i hi
      obtain ⟨ok,e⟩ := hN (stage x i)
      have le : r.val (stage x i).length ≤ T :=
        (r.valid _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (Nat.add_le_add_right (limit a A ha x i hi.le) 2) _))
      obtain ⟨halt,eq⟩ := stable N _ _ _ ok le
      exact ⟨halt,eq.trans e⟩
    · apply Nat.le_trans _ (doubling (L := bits x.length ^ a)
        (Nat.pow_pos (by unfold bits; omega)) D r.coeff r.deg)
      have le : rounds a A x ≤ D*bits x.length^a :=
        Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right le _)
        (Nat.mul_le_mul_right _ le)) le_rfl
  obtain ⟨hm,e⟩ := hM x
  change result M (p.val x.length) x = encodeNat (rounds a A x) ++ stage x 0 at e
  rw [← e] at h
  have hc : p.val x.length+1+(result M (p.val x.length) x).length+1 ≤ clock a H x.length := by
    have le := ProjectedCensusFV2Composition.length M (p.val x.length) x
    apply Nat.le_trans _ (ProjectedCensusFV2Charges.dyadic (2*p+2) x.length a ha)
    change _ ≤ 2*p.val x.length+2
    omega
  obtain ⟨stop,out⟩ := compose M _ x _ _ hm h.1 _
    ((Nat.add_le_add hc le_rfl).trans (ProjectedCensusFV2Charges.plus a H V x.length))
  exact ⟨stop,out.trans h.2⟩

theorem consume {a : Nat} {f g : Word → Word} (hf : Time a f) (hg : Poly f g) :
    Time a g := by
  obtain ⟨A,q,k,M,hM⟩ := hf
  obtain ⟨p,r,l,N,hN⟩ := hg
  refine ⟨A+2+bound A p.coeff p.deg+1,_,_,chain M N,fun x => ?_⟩
  obtain ⟨hm,e⟩ := hM x
  obtain ⟨hn,z⟩ := hN x
  rw [← e] at hn z
  have le := ProjectedCensusFV2Composition.length M (clock a A x.length) x
  obtain ⟨stop,out⟩ := compose M N x _ _ hm hn _
    (Nat.le_trans (Nat.add_le_add (show _ ≤ 2*clock a A x.length+2 by omega)
      ((p.valid _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le 2) _))))
      (ProjectedCensusFV2PaddingCost.transfer (L := bits x.length^a)
        (Nat.pow_pos (by unfold bits; omega)) A p.coeff p.deg))
  exact ⟨stop,out.trans z⟩

end ProjectedCensusFV2PadMachine

#print axioms ProjectedCensusFV2PadMachine.stage
#print axioms ProjectedCensusFV2PadMachine.rounds
#print axioms ProjectedCensusFV2PadMachine.padded
#print axioms ProjectedCensusFV2PadMachine.size
#print axioms ProjectedCensusFV2PadMachine.limit
#print axioms ProjectedCensusFV2PadMachine.startTime
#print axioms ProjectedCensusFV2PadMachine.time
#print axioms ProjectedCensusFV2PadMachine.consume
