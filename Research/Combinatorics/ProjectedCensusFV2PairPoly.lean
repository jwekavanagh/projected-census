module
public import Research.Combinatorics.ProjectedCensusFV2SwitchPair

@[expose] public section
namespace ProjectedCensusFV2PairPoly
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)

open ProjectedCensusFV2Inclusion (fstWord peel)
open ProjectedCensusFV2SwitchPair (swap)
open ProjectedCensusFV2TruthTable (constant_time)
variable {α : Type} {x y z : α → Word}

theorem applyTime (x : α → Word) {f : FunctionOnBits} (h : Time 1 f) :
    Poly x (fun i => f (x i)) := reindex ((total _).mpr h) x

theorem first (x y : α → Word) : Poly (fun i => entry (x i) ++ y i) x := by
  simpa only [ProjectedCensusFV2Inclusion.pair] using
    applyTime (fun i => entry (x i) ++ y i) ProjectedCensusFV2Inclusion.linear

theorem second (x y : α → Word) : Poly (fun i => entry (x i) ++ y i) y :=
  thenRun (swap x y) (first y x)

theorem duplicate (x : α → Word) : Poly x (fun i => entry (x i) ++ x i) :=
  applyTime x ProjectedCensusFV2Duplicate.linear

theorem escape (x : α → Word) : Poly x (fun i => entry (x i)) := by
  have e := applyTime x (ProjectedCensusFV2Duplicate.retain _ (constant_time (some false)))
  simpa only [List.append_nil] using thenRun e (swap (fun _ => []) x)

theorem carry (h : Poly x y) (z : α → Word) :
    Poly (fun i => entry (x i) ++ z i) (fun i => y i ++ z i) := by
  obtain ⟨p,q,k,M,hM⟩ := h
  refine ⟨3*input+3+num p.coeff*(input+2)^p.deg,_,_,
    ProjectedCensusFV2Drain.extra (ProjectedCensusFV2Splice.chain peel M),fun i => ?_⟩
  let w := entry (x i) ++ z i
  have hw : fstWord w = x i := ProjectedCensusFV2Inclusion.pair _ _
  have len : (x i).length ≤ w.length := by
    rw [← hw]
    exact ProjectedCensusFV2Composition.length _ _ _
  have le : 3*w.length+3+p.val (x i).length ≤
      3*w.length+3+p.coeff*(w.length+2)^p.deg :=
    Nat.add_le_add le_rfl ((p.valid _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right len _) _)))
  have stop : Halted M (p.val (x i).length) (fstWord w) := by rw [hw]; exact (hM i).1
  obtain ⟨ok,out⟩ := ProjectedCensusFV2Carry.execute M w _ _ stop le
  have rem : ProjectedCensusFV2Carry.remaining w = z i := by
    simpa [ProjectedCensusFV2Carry.carry,w] using
      ProjectedCensusFV2Carry.pair (x i) (z i) (fun _ => [])
  rw [hw,rem,(hM i).2] at out
  exact ⟨ok,out⟩

theorem concat (h : Poly x y) (g : Poly x z) : Poly x (fun i => y i ++ z i) :=
  thenRun (thenRun (thenRun (duplicate x) (carry (thenRun g (escape z)) x)) (swap z x))
    (carry h z)

theorem pair (h : Poly x y) (g : Poly x z) : Poly x (fun i => entry (y i) ++ z i) :=
  concat (thenRun h (escape y)) g

theorem ident (x : α → Word) : Poly x x := thenRun (duplicate x) (first x x)

theorem constant (x : α → Word) (w : Word) : Poly x (fun _ => w) := by
  induction w with
  | nil => exact applyTime x (constant_time none)
  | cons b w ih => exact concat (applyTime x (constant_time (some b))) ih
end ProjectedCensusFV2PairPoly

#print axioms ProjectedCensusFV2PairPoly.applyTime
#print axioms ProjectedCensusFV2PairPoly.first
#print axioms ProjectedCensusFV2PairPoly.second
#print axioms ProjectedCensusFV2PairPoly.duplicate
#print axioms ProjectedCensusFV2PairPoly.escape
#print axioms ProjectedCensusFV2PairPoly.carry
#print axioms ProjectedCensusFV2PairPoly.concat
#print axioms ProjectedCensusFV2PairPoly.pair
#print axioms ProjectedCensusFV2PairPoly.ident
#print axioms ProjectedCensusFV2PairPoly.constant
