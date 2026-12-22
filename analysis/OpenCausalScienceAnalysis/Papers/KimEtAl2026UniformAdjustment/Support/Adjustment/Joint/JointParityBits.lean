import Init.Data.Fin.Lemmas
import Init.Data.Bool
import Init.Omega

/-!
A finite binary path with a report at its left endpoint and a parity report
on each edge. The roots and the complete reports are equivalent encodings.
Flipping one missing report flips the endpoint outcome without modifying
the retained reports.
-/

namespace NPAdjustment.JointParity

abbrev Bits (n : Nat) := Fin (n + 1) → Bool

def prefixParity (bits : Nat → Bool) : Nat → Bool
  | 0 => bits 0
  | n + 1 => Bool.xor (prefixParity bits n) (bits (n + 1))

def reportStream (bits : Nat → Bool) : Nat → Bool
  | 0 => bits 0
  | n + 1 => Bool.xor (bits n) (bits (n + 1))

theorem prefixParity_congr {b c : Nat → Bool} (n : Nat)
    (h : ∀ i, i ≤ n → b i = c i) : prefixParity b n = prefixParity c n := by
  induction n with
  | zero => exact h 0 (Nat.le_refl _)
  | succ n ih =>
    simp only [prefixParity]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h _ (Nat.le_refl _)]

theorem prefixParity_reportStream (b : Nat → Bool) (i : Nat) :
    prefixParity (reportStream b) i = b i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [prefixParity, reportStream, ih]
    cases b i <;> cases b (i + 1) <;> rfl

theorem reportStream_prefixParity (b : Nat → Bool) (i : Nat) :
    reportStream (prefixParity b) i = b i := by
  cases i with
  | zero => rfl
  | succ i =>
    simp only [reportStream, prefixParity]
    cases prefixParity b i <;> cases b (i + 1) <;> rfl

def flipStream (b : Nat → Bool) (j : Nat) (i : Nat) : Bool :=
  if i = j then !(b i) else b i

theorem prefixParity_flipStream {b : Nat → Bool} {j n : Nat} (hj : j ≤ n) :
    prefixParity (flipStream b j) n = !(prefixParity b n) := by
  induction n with
  | zero =>
    have h : j = 0 := by omega
    subst j
    simp [prefixParity, flipStream]
  | succ n ih =>
    by_cases h : j = n + 1
    · subst j
      have hPrefix : prefixParity (flipStream b (n + 1)) n = prefixParity b n :=
        prefixParity_congr n (fun i hi => by simp [flipStream, show i ≠ n + 1 by omega])
      simp only [prefixParity, hPrefix, flipStream]
      cases prefixParity b n <;> cases b (n + 1) <;> rfl
    · have hPrefix := ih (show j ≤ n by omega)
      simp only [prefixParity, hPrefix, flipStream, ite_eq_right (Ne.symm h)]
      cases prefixParity b n <;> cases b (n + 1) <;> rfl

/-- A padded stream gives access to finite coordinates in the recurrences. -/
def stream {n : Nat} (b : Fin (n + 1) → Bool) (i : Nat) : Bool :=
  if h : i < n + 1 then b ⟨i, h⟩ else false

def reports {n : Nat} (b : Fin (n + 1) → Bool) (i : Fin (n + 1)) : Bool :=
  reportStream (stream b) i

def roots {n : Nat} (b : Fin (n + 1) → Bool) (i : Fin (n + 1)) : Bool :=
  prefixParity (stream b) i

theorem stream_fin {n : Nat} (b : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    stream b i = b i := by simp [stream, i.isLt]

theorem stream_reports {n : Nat} (b : Fin (n + 1) → Bool) {i : Nat} (h : i < n + 1) :
    stream (reports b) i = reportStream (stream b) i := by simp [stream, reports, h]

theorem stream_roots {n : Nat} (b : Fin (n + 1) → Bool) {i : Nat} (h : i < n + 1) :
    stream (roots b) i = prefixParity (stream b) i := by simp [stream, roots, h]

theorem roots_reports {n : Nat} (b : Fin (n + 1) → Bool) : roots (reports b) = b := by
  funext i
  unfold roots
  rw [prefixParity_congr i (fun j hj => stream_reports b (Nat.lt_of_le_of_lt hj i.isLt)),
    prefixParity_reportStream, stream_fin]

theorem reports_roots {n : Nat} (b : Fin (n + 1) → Bool) : reports (roots b) = b := by
  funext i
  unfold reports
  obtain ⟨i, hi⟩ := i
  cases i with
  | zero =>
    change stream (roots b) 0 = b ⟨0, hi⟩
    rw [stream_roots b hi]
    exact stream_fin b ⟨0, hi⟩
  | succ i =>
    change Bool.xor (stream (roots b) i) (stream (roots b) (i + 1)) = b ⟨i + 1, hi⟩
    rw [stream_roots b (show i < n + 1 by omega), stream_roots b hi]
    exact (reportStream_prefixParity (stream b) (i + 1)).trans (stream_fin b ⟨i + 1, hi⟩)

def flipReport {n : Nat} (b : Fin (n + 1) → Bool) (j i : Fin (n + 1)) : Bool :=
  if i = j then !(b i) else b i

theorem flipReport_involutive {n : Nat} (b : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    flipReport (flipReport b j) j = b := by
  funext i
  by_cases h : i = j <;> simp [flipReport, h]

theorem stream_flipReport {n : Nat} (b : Fin (n + 1) → Bool) (j : Fin (n + 1))
    {i : Nat} (hi : i < n + 1) : stream (flipReport b j) i = flipStream (stream b) j i := by
  have he : (⟨i, hi⟩ : Fin (n + 1)) = j ↔ i = (j : Nat) :=
    ⟨congrArg Fin.val, fun h => Fin.ext h⟩
  simp [stream, flipReport, flipStream, hi, he]

theorem roots_flip_last {n : Nat} (b : Fin (n + 1) → Bool) (j : Fin (n + 1)) :
    roots (flipReport b j) (Fin.last n) = !(roots b (Fin.last n)) := by
  change prefixParity (stream (flipReport b j)) n = !(prefixParity (stream b) n)
  rw [prefixParity_congr n (fun i hi => stream_flipReport b j (Nat.lt_succ_of_le hi))]
  exact prefixParity_flipStream (Nat.le_of_lt_succ j.isLt)

end NPAdjustment.JointParity
