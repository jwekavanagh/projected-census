module
public import Research.Combinatorics.ProjectedCensusFV2PreCheck
public import Research.Combinatorics.ProjectedCensusFV2SeedList
public import Research.Combinatorics.ProjectedCensusFV2Affine
public import Research.Combinatorics.ProjectedCensusFV2ProgramEncode

@[expose] public section
namespace ProjectedCensusFV2ForcedBits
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

/-- A side bit selects one of two ordinary circuits with independent witness inputs. -/
abbrev Side := Bool → Verifier

def packet (m tag : ℕ) (s : Side) : Word :=
  let a := entry (encode (s false) 0)
  let b := entry (encode (s true) 0)
  a ++ (b ++ (encodeNat tag ++ List.replicate (m-(a.length+b.length+tag+1)) false))

def Fits (m tag : ℕ) (s : Side) :=
  (entry (encode (s false) 0)).length + (entry (encode (s true) 0)).length + tag + 1 ≤ m

theorem packet_size {m tag : ℕ} {s : Side} (h : Fits m tag s) :
    (packet m tag s).length = m ∧ ∀ b, (s b).n ≤ m := by
  unfold Fits at h
  constructor
  · simp only [packet,List.length_append,List.length_replicate,encodeNat,List.length_cons,
      List.length_nil]
    omega
  · simp only [entry_length] at h
    intro b
    have := (codec (s b) 0 []).2.1
    cases b <;> omega

abbrev Batch (t : ℕ) := Fin t → Side

def stream {t : ℕ} (m : ℕ) (s : Batch t) :=
  serialize (List.ofFn (fun i => packet m i.val (s i)))

def Forced {t : ℕ} (s : Batch t) (z : Bits t) :=
  ∀ i b, (∃ w, Accept (s i b).n (s i b).o (s i b).gs w) ↔ bit (z i) = b

def side (m : ℕ) (u : Word) (i : ℕ) := u[i*(m+1)]?.getD false

def chunk (m : ℕ) (u : Word) (i n : ℕ) : Word :=
  List.ofFn fun j : Fin n => u[i*(m+1)+1+j.val]?.getD false

def labels (t m : ℕ) (u : Word) : Bits t := fun i => digit (side m u i.val)

def accepts (m : ℕ) (u : Word) (i : ℕ) (s : Side) :=
  let v := s (side m u i)
  acceptB v.n v.o v.gs (chunk m u i v.n)

def joint {t : ℕ} (m : ℕ) (s : Batch t) (u : Word) :=
  (List.ofFn (fun i => accepts m u i.val (s i))).all id

theorem unique {t m : ℕ} {s : Batch t} {z : Bits t} (h : Forced s z)
    (u : Word) (hu : joint m s u = true) : labels t m u = z := by
  funext i
  have hv : accepts m u i.val (s i) = true :=
    List.all_eq_true.mp hu _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
  have eq := (h i (side m u i.val)).mp ⟨_,(acceptB_spec _ _ _ _).mp hv⟩
  unfold labels
  rw [← eq]
  exact (show ∀ a : ZMod 2, digit (bit a) = a by decide) _

end ProjectedCensusFV2ForcedBits

#print axioms ProjectedCensusFV2ForcedBits.packet
#print axioms ProjectedCensusFV2ForcedBits.Fits
#print axioms ProjectedCensusFV2ForcedBits.packet_size
#print axioms ProjectedCensusFV2ForcedBits.stream
#print axioms ProjectedCensusFV2ForcedBits.Forced
#print axioms ProjectedCensusFV2ForcedBits.side
#print axioms ProjectedCensusFV2ForcedBits.chunk
#print axioms ProjectedCensusFV2ForcedBits.labels
#print axioms ProjectedCensusFV2ForcedBits.accepts
#print axioms ProjectedCensusFV2ForcedBits.joint
#print axioms ProjectedCensusFV2ForcedBits.unique
