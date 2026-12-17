module
public import Research.Combinatorics.ProjectedCensusFV2SkipBits

@[expose] public section
namespace ProjectedCensusFV2CircuitHeader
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

open ProjectedCensusFV8G (Verifier)
open ProjectedCensusFV2Envelope (bits)
open ProjectedCensusFV2UnaryParts (pieces wire)
open ProjectedCensusFV2SkipBits (plus afterWord)

def size (s : Verifier) := s.n+s.gs.length
def width (s : Verifier) := bits (size s)

theorem cap (s : Verifier) : size s ≤ 2^width s :=
  le_trans (Nat.le_add_right _ 2) (Nat.le_of_lt Nat.lt_log2_self)

theorem header (s : α → Verifier) (d : α → ℕ) (h : Poly x (fun i => encode (s i) (d i))) :
    Poly x (fun i => encodeNat (s i).n) ∧ Poly x (fun i => encodeNat (d i)) ∧
    Poly x (fun i => encodeNat (s i).gs.length) ∧
    Poly x (fun i => encodeNat (width (s i))) ∧
    Poly x (fun i => word (width (s i)) (s i).o ++ payload (width (s i)) (s i).gs) := by
  simp only [encode,List.append_assoc] at h
  obtain ⟨n,h⟩ := pieces (fun i => (s i).n) _ h
  obtain ⟨t,h⟩ := pieces d _ h
  obtain ⟨g,h⟩ := pieces (fun i => (s i).gs.length) _ h
  exact ⟨n,t,g,thenRun (plus _ _ n g) (ProjectedCensusFV2WidthScan.width (fun i => size (s i))),h⟩

theorem addresses (s : α → Verifier) (d : α → ℕ) :
    let src := fun i => encode (s i) (d i)
    Poly src (fun i => encodeNat (s i).o) ∧
    Poly src (fun i => payload (width (s i)) (s i).gs) := by
  intro src
  obtain ⟨_,_,_,w,p⟩ := header s d (ident src)
  have fit (i : α) := (s i).ho.trans_le (cap (s i))
  have le (i : α) := (s i).ho.le.trans (codec (s i) (d i) []).2.1
  exact ⟨wire _ _ _ w p fit le,afterWord _ _ _ w p⟩
end ProjectedCensusFV2CircuitHeader

#print axioms ProjectedCensusFV2CircuitHeader.size
#print axioms ProjectedCensusFV2CircuitHeader.width
#print axioms ProjectedCensusFV2CircuitHeader.cap
#print axioms ProjectedCensusFV2CircuitHeader.header
#print axioms ProjectedCensusFV2CircuitHeader.addresses
