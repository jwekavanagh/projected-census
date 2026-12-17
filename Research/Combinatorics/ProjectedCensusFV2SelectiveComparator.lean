module
public import Research.Combinatorics.ProjectedCensusFV2AvoidTime

@[expose] public section
namespace ProjectedCensusFV2SelectiveComparator
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word word_length word_value)
variable {α : Type} {x : α → Word}
open ProjectedCensusFV2UnaryParts (pieces)
open ProjectedCensusFV2SkipBits (plus)
open ProjectedCensusFV2Envelope (serialize reply_count)
open ProjectedCensusFV2RangeLoop (Index params row generate)
open ProjectedCensusFV2UnaryMath (params_spec)
open ProjectedCensusFV2ListScan (pack strip data emit)
open ProjectedCensusFV2ListEmit (each loop mapWords mapBits)
open ProjectedCensusFV2UnaryEq (branch)
open ProjectedCensusFV2WordOps
open ProjectedCensusFV2Selector (Reduction Selects evaluate)
open ProjectedCensusFV2Choice (PolyBinary)
open ProjectedCensusFV2Vote

open ProjectedCensusFV2Avoid (path missing)
open ProjectedCensusFV2Selector (schedule query_count logarithmic)
open ProjectedCensusFV2Masks (maxLen SAT)
open ProjectedCensusFV2Bridge (Inputs answer)
open ProjectedCensusFV2Logarithm (LogComparable threshold dominate)
open ProjectedCensusFV2TupleClock (comparator)
open ProjectedCensusFV2TruthTable (TruthTable query_bound)
open ProjectedCensusFV2Choice (Selective)

def output (sel : Word → Word → Word) (r : Reduction Word Word) (xs : Inputs) :=
  (path (vectors sel r xs) xs.length).1

theorem gap (r : Reduction Word Word) (sel : Word → Word → Word) (b : ℕ)
    (bound : ∀ w : Word, (r.queries w).length ≤ (w.length+2)^b)
    (xs : Inputs) (h : schedule (maxLen xs) b ≤ xs.length) :
    (vectors sel r xs).length < 2^xs.length := by
  have e := query_count r xs ((maxLen xs+2)^b) (fun w hw => (bound w).trans
    (Nat.pow_le_pow_left (Nat.add_le_add_right (ProjectedCensusFV2Transfer.maxBound xs w hw) 2) _))
  rw [vectors,List.length_map,List.length_range]
  exact lt_of_le_of_lt (Nat.succ_le_succ e) (ProjectedCensusFV2VoteList.gap _ _ _ h)

theorem size (sel : Word → Word → Word) (r : Reduction Word Word) (xs : Inputs) :
    (output sel r xs).length = xs.length := ProjectedCensusFV2Avoid.length _ _

theorem timed (sel : Word → Word → Word) (r : Reduction Word Word)
    (t : PolyBinary sel) (hq : Time 1 (fun w => serialize (r.queries w)))
    (hr : PolyBinary (fun w a => [r.rule w a])) : Poly serialize (output sel r) :=
  ProjectedCensusFV2AvoidTime.avoid (vectors sel r) List.length
    (ProjectedCensusFV2VoteList.generated t hq hr id (ident serialize))
    (ProjectedCensusFV2ListScan.length id (ident serialize))

theorem transfer (A : Language) (hs : Selective A) (ht : TruthTable SAT A) : LogComparable := by
  classical
  obtain ⟨sel,t,good⟩ := hs
  obtain ⟨r,hq,hr,h⟩ := ht
  obtain ⟨b,bound⟩ := query_bound r hq
  obtain ⟨f,⟨C,q,k,M,hM⟩,e⟩ := ProjectedCensusFV2Totalize.extend (timed sel r t hq hr)
  have out (xs : Inputs) : algorithm M 1 C (serialize xs) = output sel r xs :=
    (hM _).2.trans (e xs)
  let B := (b+3)*(b+2)
  refine ⟨(B:ℝ)*2^1+1,by positivity,q,k,C,M,fun xs =>
    ⟨(hM _).1,by rw [out,size]⟩,?_⟩
  intro xs promised agree
  have le : schedule (maxLen xs) b ≤ xs.length := by
    refine (logarithmic _ _).trans (le_trans ?_ ((dominate B 1 _).trans promised))
    rw [pow_one,Nat.mul_comm B]
    exact le_rfl
  have miss : output sel r xs ∉ vectors sel r xs := missing _ _ (gap r sel b bound xs le)
  let a := fun y => decide (A y)
  have correct := h a (fun y => by simp [a])
  apply miss
  have eq : output sel r xs = xs.map (evaluate r a) := by
    apply List.ext_getElem (by rw [size,List.length_map])
    intro i hi _
    have lt := hi.trans_eq (size sel r xs)
    have p := agree i lt
    simp only [answer,lt,↓reduceDIte,comparator,out,List.getElem?_eq_getElem hi,
      Option.getD_some] at p
    rw [List.getElem_map]
    exact Bool.eq_iff_iff.mpr (p.trans (correct _).symm)
  rw [eq]
  exact listed sel r xs A good

end ProjectedCensusFV2SelectiveComparator

#print axioms ProjectedCensusFV2SelectiveComparator.output
#print axioms ProjectedCensusFV2SelectiveComparator.gap
#print axioms ProjectedCensusFV2SelectiveComparator.size
#print axioms ProjectedCensusFV2SelectiveComparator.timed
#print axioms ProjectedCensusFV2SelectiveComparator.transfer
