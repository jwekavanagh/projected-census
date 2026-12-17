import Lean

namespace Research.ProjectedCensus.DAG

/-- Newest register first. Every gate writes exactly one new register. -/
inductive Op where
  | zero | one | copy | neg | conj | parity | oracle
  deriving Repr, DecidableEq

structure Gate where
  op : Op
  refs : List Nat
  deriving Repr, DecidableEq

def arityOK (g : Gate) : Prop :=
  match g.op with
  | .zero | .one => g.refs.length = 0
  | .copy | .neg => g.refs.length = 1
  | .conj | .parity => g.refs.length = 2
  | .oracle => True

def read : List Bool → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, n + 1 => read xs n

def readList (xs : List Bool) : List Nat → List Bool
  | [] => []
  | r :: rs => read xs r :: readList xs rs

def applyOp (O : List Bool → Bool) : Op → List Bool → Bool
  | .zero, [] => false
  | .one, [] => true
  | .copy, [a] => a
  | .neg, [a] => !a
  | .conj, [a, b] => a && b
  | .parity, [a, b] => a != b
  | .oracle, bs => O bs
  | _, _ => false

def evalGate (O : List Bool → Bool) (g : Gate) (xs : List Bool) : Bool :=
  applyOp O g.op (readList xs g.refs)

def run (O : List Bool → Bool) : List Gate → List Bool → List Bool
  | [], xs => xs
  | g :: gs, xs => run O gs (evalGate O g xs :: xs)

def WellFormed (n : Nat) : List Gate → Prop
  | [] => True
  | g :: gs => arityOK g ∧ (∀ r ∈ g.refs, r < n) ∧ WellFormed (n + 1) gs

/-- One unit for the gate and one per explicit wire, including oracle wires.
This is an occurrence count, not an encoded bit-length theorem. -/
def occurrences : List Gate → Nat
  | [] => 0
  | g :: gs => 1 + g.refs.length + occurrences gs

theorem read_append (xs tail : List Bool) (i : Nat) (h : i < xs.length) :
    read (xs ++ tail) i = read xs i := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      change read (xs ++ tail) i = read xs i
      exact ih i (by
        simp only [List.length_cons] at h
        omega)

theorem readList_append (xs tail : List Bool) (rs : List Nat)
    (h : ∀ r ∈ rs, r < xs.length) :
    readList (xs ++ tail) rs = readList xs rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht : ∀ a ∈ rs, a < xs.length := by
      intro a ha
      exact h a (by simp [ha])
    simp only [readList]
    rw [read_append xs tail r hr, ih ht]

theorem readList_length (xs : List Bool) (rs : List Nat) :
    (readList xs rs).length = rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [readList, ih]

theorem evalGate_append (O : List Bool → Bool) (g : Gate) (xs tail : List Bool)
    (h : ∀ r ∈ g.refs, r < xs.length) :
    evalGate O g (xs ++ tail) = evalGate O g xs := by
  unfold evalGate
  rw [readList_append xs tail g.refs h]

theorem run_length (O : List Bool → Bool) (gs : List Gate) (xs : List Bool) :
    (run O gs xs).length = xs.length + gs.length := by
  induction gs generalizing xs with
  | nil => simp [run]
  | cons g gs ih =>
    simp only [run, ih, List.length_cons]
    omega

theorem run_append (O : List Bool → Bool) (a b : List Gate) (xs : List Bool) :
    run O (a ++ b) xs = run O b (run O a xs) := by
  induction a generalizing xs with
  | nil => rfl
  | cons g a ih => exact ih (evalGate O g xs :: xs)

theorem wf_mono (gs : List Gate) (n m : Nat) (hnm : n ≤ m)
    (h : WellFormed n gs) : WellFormed m gs := by
  induction gs generalizing n m with
  | nil => trivial
  | cons g gs ih =>
    rcases h with ⟨ha, hr, ht⟩
    exact ⟨ha, fun r hm => Nat.lt_of_lt_of_le (hr r hm) hnm,
      ih (n + 1) (m + 1) (by omega) ht⟩

theorem wf_append (a b : List Gate) (n : Nat)
    (ha : WellFormed n a) (hb : WellFormed (n + a.length) b) :
    WellFormed n (a ++ b) := by
  induction a generalizing n with
  | nil => simpa using hb
  | cons g a ih =>
    rcases ha with ⟨ha, hr, ht⟩
    have he : n + 1 + a.length = n + (g :: a).length := by
      simp only [List.length_cons]
      omega
    have hb' : WellFormed (n + 1 + a.length) b := by rw [he]; exact hb
    exact ⟨ha, hr, ih (n + 1) ht hb'⟩

/-- No hidden register (including a residual decoder register) can affect a
well-formed program whose declared input is the supplied prefix. -/
theorem run_prefix (O : List Bool → Bool) (gs : List Gate) (xs tail : List Bool)
    (h : WellFormed xs.length gs) :
    run O gs (xs ++ tail) = run O gs xs ++ tail := by
  induction gs generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    rcases h with ⟨_, hr, ht⟩
    simp only [run]
    rw [evalGate_append O g xs tail hr]
    change run O gs ((evalGate O g xs :: xs) ++ tail) =
      run O gs (evalGate O g xs :: xs) ++ tail
    apply ih
    simpa only [List.length_cons] using ht

theorem occurrences_append (a b : List Gate) :
    occurrences (a ++ b) = occurrences a + occurrences b := by
  induction a with
  | nil => simp [occurrences]
  | cons g a ih => simp [occurrences, ih, Nat.add_assoc]

/-- Prefix-normal decoder interface: the first v registers are its outputs.
No decoder output is expanded as a formula. -/
def decoded (O : List Bool → Bool) (decoder : List Gate)
    (xs : List Bool) (v : Nat) : List Bool := (run O decoder xs).take v

theorem compose_wf (decoder verifier : List Gate) (n v : Nat)
    (hd : WellFormed n decoder) (hv : WellFormed v verifier)
    (hfit : v ≤ n + decoder.length) : WellFormed n (decoder ++ verifier) :=
  wf_append decoder verifier n hd
    (wf_mono verifier v (n + decoder.length) hfit hv)

/-- Exact semantics of flattened composition with residual registers retained.
The same oracle O is used on both sides, with all query bits preserved. -/
theorem compose_semantics (O : List Bool → Bool) (decoder verifier : List Gate)
    (xs : List Bool) (v : Nat) (hv : WellFormed v verifier)
    (hfit : v ≤ xs.length + decoder.length) :
    run O (decoder ++ verifier) xs =
      run O verifier (decoded O decoder xs v) ++ (run O decoder xs).drop v := by
  have hfit' : v ≤ (run O decoder xs).length := by rw [run_length]; exact hfit
  have hlen : (decoded O decoder xs v).length = v := by
    simp [decoded, List.length_take, Nat.min_eq_left hfit']
  have hw : WellFormed (decoded O decoder xs v).length verifier := by
    rw [hlen]
    exact hv
  rw [run_append]
  calc
    run O verifier (run O decoder xs) =
        run O verifier (decoded O decoder xs v ++ (run O decoder xs).drop v) := by
          simp only [decoded, List.take_append_drop]
    _ = _ := run_prefix O verifier _ _ hw

end Research.ProjectedCensus.DAG

#print axioms Research.ProjectedCensus.DAG.readList_length
#print axioms Research.ProjectedCensus.DAG.run_length
#print axioms Research.ProjectedCensus.DAG.run_append
#print axioms Research.ProjectedCensus.DAG.run_prefix
#print axioms Research.ProjectedCensus.DAG.occurrences_append
#print axioms Research.ProjectedCensus.DAG.compose_wf
#print axioms Research.ProjectedCensus.DAG.compose_semantics
