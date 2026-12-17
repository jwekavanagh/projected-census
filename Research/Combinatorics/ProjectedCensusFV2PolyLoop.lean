module
public import Research.Combinatorics.ProjectedCensusFV2LoopClock
public import Research.Combinatorics.ProjectedCensusFV2Time

@[expose] public section
namespace ProjectedCensusFV2PolyLoop
open ProjectedCensusFV2WireCodec ProjectedCensusFV2Transducer ProjectedCensusFV2Time
open ProjectedCensusFV2Envelope (Bound num input)
open ProjectedCensusFV8C (encodeNat)

variable {α β : Type}

def Poly (x y : α → Word) :=
  ∃ p : Bound, ∃ q k, ∃ M : Table q k, ∀ i,
    Halted M (p.val (x i).length) (x i) ∧ result M (p.val (x i).length) (x i) = y i

theorem total (f : FunctionOnBits) : Poly id f ↔ Time 1 f := by
  rw [polynomial]
  constructor
  · rintro ⟨p,q,k,M,h⟩
    refine ⟨p.coeff,p.deg,q,k,M,fun x => ?_⟩
    obtain ⟨ok,e⟩ := stable M _ _ x (h x).1 (p.valid x.length)
    exact ⟨ok,e.trans (h x).2⟩
  · rintro ⟨B,d,q,k,M,h⟩
    exact ⟨num B*(input+2)^d,q,k,M,h⟩

theorem reindex {x y : α → Word} (h : Poly x y) (f : β → α) :
    Poly (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨p,q,k,M,hM⟩ := h
  exact ⟨p,q,k,M,fun i => hM (f i)⟩

theorem thenRun {x y z : α → Word} (h : Poly x y) (g : Poly y z) : Poly x z := by
  obtain ⟨p,q,k,M,hM⟩ := h
  obtain ⟨r,u,l,N,hN⟩ := g
  refine ⟨2*p+2+num r.coeff*(p+2)^r.deg,_,_,ProjectedCensusFV2Splice.chain M N,fun i => ?_⟩
  obtain ⟨ok,e⟩ := hM i
  obtain ⟨stop,out⟩ := hN i
  have le := ProjectedCensusFV2Composition.length M (p.val (x i).length) (x i)
  rw [e] at le
  rw [← e] at stop out
  refine And.imp_right (fun a => a.trans out) (ProjectedCensusFV2Composition.compose M N _ _ _ ok stop _ ?_)
  rw [e]
  apply Nat.add_le_add
  · change _ ≤ 2*p.val (x i).length+2
    omega
  · exact (r.valid _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right le _) _))

theorem bounded (n : α → ℕ) (s : α → ℕ → Word) (B : Bound)
    (size : ∀ i j, j ≤ n i → (s i j).length ≤ B.val (encodeNat (n i) ++ s i 0).length)
    (step : Poly (fun a : {a : α × ℕ // a.2 < n a.1} => s a.val.1 a.val.2)
      (fun a => s a.val.1 (a.val.2+1))) :
    Poly (fun i => encodeNat (n i) ++ s i 0) (fun i => s i (n i)) := by
  obtain ⟨p,q,k,M,h⟩ := step
  let T := num p.coeff*(B+2)^p.deg
  refine ⟨input+1+input*(B+4*T+4)+(B+1),_,_,ProjectedCensusFV2Repeat.repeatTable M,fun i => ?_⟩
  let m := (encodeNat (n i) ++ s i 0).length
  apply ProjectedCensusFV2LoopClock.loop M (n i) (T.val m) (B.val m) (s i) (size i)
  · intro j hj
    obtain ⟨ok,e⟩ := h ⟨(i,j),hj⟩
    have le : p.val (s i j).length ≤ T.val m :=
      (p.valid _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
        (Nat.add_le_add_right (size i j hj.le) _) _))
    obtain ⟨stop,out⟩ := stable M _ _ _ ok le
    exact ⟨stop,out.trans e⟩
  · have le : n i ≤ m := by simp [m,encodeNat]; omega
    change _ ≤ ProjectedCensusFV2LoopClock.cost m (T.val m) (B.val m)
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add_right le _)
      (Nat.mul_le_mul_right _ le)) le_rfl
end ProjectedCensusFV2PolyLoop

#print axioms ProjectedCensusFV2PolyLoop.Poly
#print axioms ProjectedCensusFV2PolyLoop.total
#print axioms ProjectedCensusFV2PolyLoop.reindex
#print axioms ProjectedCensusFV2PolyLoop.thenRun
#print axioms ProjectedCensusFV2PolyLoop.bounded
