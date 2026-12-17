module
public import Research.Combinatorics.ProjectedCensusFV2JointSAT
public import Research.Combinatorics.ProjectedCensusFV2TaggedTime

@[expose] public section
namespace ProjectedCensusFV2ForcedCover
open ProjectedCensusFV2Triple ProjectedCensusFV2WireCodec ProjectedCensusFV2Time
open ProjectedCensusFV2Transducer
open ProjectedCensusFV2Envelope (Bound num input entry)
open ProjectedCensusFV2PolyLoop
open ProjectedCensusFV8C (encodeNat)
open ProjectedCensusFV8F (msbValue)
open ProjectedCensusFV2Stream (scan)
open ProjectedCensusFV2PairPoly
open ProjectedCensusFV8G (word_length word_value)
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
open ProjectedCensusFV2TupleClock (entry_length)
open ProjectedCensusFV2BitTab
open ProjectedCensusFV2Exact (digit bit bit_sum)
open ProjectedCensusFV2Search (Bits)
variable {b : α → ℕ} {v w z : (i : α) → Bits (b i)}
open ProjectedCensusFV2FieldWire

open ProjectedCensusFV8G (Verifier acceptB Accept acceptB_spec)
open ProjectedCensusFV2UnaryMath (mul power)
variable {m t j : α → ℕ} {u : α → Word}
open ProjectedCensusFV2ForcedBits
variable {s : (i : α) → Batch (t i)}
open ProjectedCensusFV2JointQuery (Input predicate instanceBits test affine)
open ProjectedCensusFV2Masks (SAT)
open ProjectedCensusFV2JointSAT (Compiler bound truth)
open ProjectedCensusFV2Search (select vectors)
open ProjectedCensusFV2SeedList (pairs code)
open ProjectedCensusFV2Bridge (coordinates Inputs answer Comparator)
open ProjectedCensusFV2Appendix (field cap cap_spec)
open ProjectedCensusFV2Masks (Excludes)
open ProjectedCensusFV2Projection (truncate)
variable {k : α → ℕ}

def tuple (R : Compiler) {t k : ℕ} (m : ℕ) (s : Batch t) (le : k ≤ t) (p : Bits t × Bits t) :=
  List.ofFn fun j : Fin k =>
    R.f (instanceBits m s (select t) p.1 p.2 ⟨j.val,j.isLt.trans_le le⟩)

def reply (R : Compiler) (C : Comparator) {t k : ℕ} (m : ℕ) (s : Batch t) (le : k ≤ t)
    (p : Bits t × Bits t) := coordinates k (answer C) (tuple R m s le p)

def cover (R : Compiler) (C : Comparator) {t k : ℕ} (m : ℕ) (s : Batch t)
    (ht : 0 < t) (le : k ≤ t) : List (Bits t) :=
  ProjectedCensusFV2Affine.cover (field t ht) le (reply R C m s le)

variable (R : Compiler) (C : Comparator) {t k m : ℕ} {s : Batch t} {z : Bits t}

theorem size (ht : 0 < t) (hk : 0 < k) (eight : t = 8*k) (le : k ≤ t) :
    (cover R C m s ht le).length ≤ cap t := by
  rw [cap_spec]
  have b := (ProjectedCensusFV2Affine.cover_spec (field t ht) le hk (reply R C m s le)).1
  apply (Nat.pow_le_pow_left b.le 4).trans
  rw [← pow_mul,← pow_mul,show k*(2*4) = t by omega]

theorem included (ht : 0 < t) (hk : 0 < k) (le : k ≤ t) (tm : t ≤ m)
    (fit : ∀ i, Fits m i.val (s i)) (forced : Forced s z)
    (ok : Excludes (fun i v => v i) k (bound R m) (answer C)) :
    z ∈ cover R C m s ht le := by
  apply (ProjectedCensusFV2Affine.cover_spec (field t ht) le hk (reply R C m s le)).2
  intro p e
  change truncate le (affine (select t) p.1 p.2 z) = reply R C m s le p at e
  have len : (tuple R m s le p).length = k := List.length_ofFn
  apply ok _ len
  · intro w hw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hw
    exact ProjectedCensusFV2JointSAT.size R fit tm _ _ _ _
  intro j hj
  let i : Fin k := ⟨j,hj.trans_eq len⟩
  have eq := congrArg (fun x : Bits k => bit (x i)) e
  change bit (affine (select t) p.1 p.2 z ⟨j,i.isLt.trans_le le⟩) =
    bit (digit (answer C (tuple R m s le p) j)) at eq
  rw [show ∀ b : Bool, bit (digit b) = b by decide] at eq
  change answer C (tuple R m s le p) j = true ↔ _
  rw [← eq]
  simp only [tuple,List.getElem_ofFn]
  exact (truth R fit forced _ _ _ _).symm

end ProjectedCensusFV2ForcedCover

#print axioms ProjectedCensusFV2ForcedCover.tuple
#print axioms ProjectedCensusFV2ForcedCover.reply
#print axioms ProjectedCensusFV2ForcedCover.cover
#print axioms ProjectedCensusFV2ForcedCover.size
#print axioms ProjectedCensusFV2ForcedCover.included
