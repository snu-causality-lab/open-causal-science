import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutSequence

/-!
# Checking a sequence by simplicial elimination

Vertices are ranked from last to first. Thus u → v has r v < r u.
The list of segments is also in reverse order, as in line 5.
-/

namespace Mec.CtfMec.CutPeel

open scoped Classical

variable {V : Type} {E : V → V → Prop} {A B F : Set V} {r : V → ℕ} {x y z : V}

def Ready (E : V → V → Prop) (A : Set V) (x : V) : Prop :=
  ∀ y z, y ∉ A → z ∉ A → E y x → E z x → y ≠ z → E y z

def Saturated (E : V → V → Prop) (F B : Set V) : Prop :=
  ∀ x, x ∉ F → Ready E B x → x ∈ B

inductive Steps (E : V → V → Prop) (F A : Set V) : Set V → Prop
  | refl : Steps E F A A
  | add {B : Set V} {x : V} : Steps E F A B → x ∉ F → x ∉ B → Ready E B x → Steps E F A (insert x B)

theorem Steps.least (run : Steps E F A B) {C : Set V} (ac : A ⊆ C)
    (done : Saturated E F C) : B ⊆ C := by
  induction run with
  | refl => exact ac
  | @add B x _ free _ ok ih =>
    have xc : x ∈ C := done x free (fun y z hy hz =>
      ok y z (fun h => hy (ih h)) (fun h => hz (ih h)))
    rintro w (rfl | hw)
    · exact xc
    · exact ih hw

/-- Every greedy run can be continued to saturation. -/
theorem finish [Fintype V] (E : V → V → Prop) (F A : Set V) :
    ∃ B, Steps E F A B ∧ Saturated E F B := by
  let rem := fun B : Set V => Finset.univ.filter fun x => x ∉ B
  have inRem (U : Set V) (v : V) : v ∈ rem U ↔ v ∉ U := by simp [rem]
  let remaining := fun B : Set V => (rem B).card
  have ex : ∃ k, ∃ B, Steps E F A B ∧ remaining B = k :=
    ⟨_, A, .refl, rfl⟩
  obtain ⟨B, run, hk⟩ := Nat.find_spec ex
  refine ⟨B, run, ?_⟩
  intro x free ok
  by_contra hx
  have sub : rem (insert x B) ⊂ rem B := by
    constructor
    · intro w hw
      exact (inRem B w).mpr (fun h => (inRem _ _).mp hw (Or.inr h))
    · intro bad
      have mem := bad ((inRem B x).mpr hx)
      exact (inRem _ _).mp mem (Or.inl rfl)
  have lt : remaining (insert x B) < remaining B := Finset.card_lt_card sub
  rw [hk] at lt
  exact (Nat.not_le_of_lt lt)
    (Nat.find_min' ex ⟨_, run.add free hx ok, rfl⟩)

theorem Steps.keep (run : Steps E F A B) (safe : ∀ v ∈ F, v ∉ A) :
    ∀ v ∈ F, v ∉ B := by
  intro v hv
  induction run with
  | refl => exact safe v hv
  | add _ free _ _ h =>
    rintro (eq | mem)
    · exact free (eq ▸ hv)
    · exact h mem

theorem Steps.unique (run : Steps E F A B) (sat : Saturated E F B)
    {C : Set V} (run' : Steps E F A C) (sat' : Saturated E F C) : B = C := by
  have sub : ∀ {U : Set V}, Steps E F A U → A ⊆ U := by
    intro U h
    induction h with
    | refl => exact fun _ ha => ha
    | add _ _ _ _ ih => exact fun _ ha => Or.inr (ih ha)
  exact Set.Subset.antisymm (run.least (sub run') sat') (run'.least (sub run) sat)

/-- A path in the induced graph. Its initial vertex is exempt from the
membership checks, as the first intervention may act on that vertex. -/
inductive Walk (E : V → V → Prop) (allowed : V → Prop) (x : V) : V → Prop
  | start : Walk E allowed x x
  | snoc {y z : V} : Walk E allowed x y → E y z → allowed z → Walk E allowed x z

theorem Walk.mono {p q : V → Prop} (h : Walk E p x y) (sub : ∀ w, p w → q w) :
    Walk E q x y := by
  induction h with
  | start => exact .start
  | snoc _ edge ok ih => exact .snoc ih edge (sub _ ok)

/-- The segment from O_(j-1) to O_j with the intervened vertices of c_j. -/
structure Segment (V : Type) where
  src : V
  dst : V
  omitSet : Set V

def lock (P : Set V) : List (Segment V) → Set V
  | [] => P
  | t :: ts => insert t.src (lock P ts)

def Pass (E : V → V → Prop) (P : Set V) : Set V → List (Segment V) → Prop
  | _, [] => True
  | A, t :: ts =>
    t.src ∉ lock P ts ∧ ∃ B, Steps E (lock P (t :: ts)) A B ∧
      Saturated E (lock P (t :: ts)) B ∧ t.src ∉ B ∧
      Walk E (fun v => v ∈ B ∧ v ∉ t.omitSet) t.src t.dst ∧
      Ready E B t.src ∧ Pass E P (insert t.src B) ts

/-- Perfect orientation on the vertices not yet placed. -/
structure Perfect (E : V → V → Prop) (A : Set V) (r : V → ℕ) : Prop where
  inj : Function.Injective r
  clique : ∀ x y z, x ∉ A → y ∉ A → z ∉ A → r x < r y → r x < r z →
    E y x → E z x → y ≠ z → E y z

/-- All vertices following the current source are placed by saturation,
provided every protected vertex is at or before the source. -/
theorem Perfect.filled (ord : Perfect E ∅ r) (noloop : ∀ v, ¬ E v v)
    (sat : Saturated E F B) (low : ∀ v ∈ F, r x ≤ r v) :
    ∀ y, r y < r x → y ∈ B := by
  have go : ∀ k, ∀ w, r w = k → k < r x → w ∈ B := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro w hw hk
      refine sat w (fun h => (not_le_of_gt hk) (hw ▸ low _ h)) ?_
      have before : ∀ v, v ∉ B → E v w → r w < r v := by
        intro v hv edge
        rcases lt_trichotomy (r w) (r v) with h | h | h
        · exact h
        · exact (noloop w ((ord.inj h).symm ▸ edge)).elim
        · rw [hw] at h
          exact (hv (ih (r v) h v rfl (lt_trans h hk))).elim
      intro v u hv hu ev eu
      exact ord.clique w v u (by simp) (by simp) (by simp)
        (before _ hv ev) (before _ hu eu) ev eu
  exact fun y => go (r y) y rfl

/-- Move the vertex just placed to the end of the residual order. -/
noncomputable def last (x : V) (r : V → ℕ) (v : V) : ℕ :=
  if v = x then 0 else r v + 1

theorem Perfect.restore (ord : Perfect E (insert x A) r) (ok : Ready E A x) :
    Perfect E A (last x r) := by
  constructor
  · intro u v eq
    by_cases hu : u = x <;> by_cases hv : v = x
    · exact hu.trans hv.symm
    · simp [last, hu, hv] at eq
    · simp [last, hu, hv] at eq
    · apply ord.inj
      simpa [last, hu, hv] using eq
  · intro u v w hu hv hw h1 h2 ev ew diff
    by_cases e : u = x
    · subst u
      exact ok v w hv hw ev ew diff
    have vne : v ≠ x := by
      intro h
      simp [last, h] at h1
    have wne : w ≠ x := by
      intro h
      simp [last, h] at h2
    exact ord.clique u v w (by simp [e, hu]) (by simp [vne, hv]) (by simp [wne, hw])
      (by simpa [last, e, vne] using h1) (by simpa [last, e, wne] using h2) ev ew diff

/-- The source vertices are ordered, with P before all of them.
An already placed vertex counts as following every remaining source. -/
def Fits (E : V → V → Prop) (P A : Set V) (r : V → ℕ) : List (Segment V) → Prop
  | [] => True
  | t :: ts =>
    (∀ v ∈ lock P ts, r t.src < r v) ∧
    Walk E (fun v => (v ∈ A ∨ r v < r t.src) ∧ v ∉ t.omitSet) t.src t.dst ∧
    Fits E P A r ts

variable {P : Set V} {ts : List (Segment V)}

theorem Fits.restore (h : Fits E P (insert x A) r ts) (free : x ∉ lock P ts) :
    Fits E P A (last x r) ts := by
  induction ts with
  | nil => trivial
  | cons t ts ih =>
    rw [lock] at free
    have ne : t.src ≠ x := fun e => free (Or.inl e.symm)
    have remain : x ∉ lock P ts := fun e => free (Or.inr e)
    rw [Fits] at h ⊢
    refine ⟨?_, h.2.1.mono ?_, ih h.2.2 remain⟩
    · intro v hv
      have vn : v ≠ x := fun eq => remain (eq ▸ hv)
      simpa [last, ne, vn] using h.1 v hv
    · rintro v ⟨hv, good⟩
      refine ⟨?_, good⟩
      by_cases vn : v = x
      · exact Or.inr (by simp [last, vn, ne])
      · rcases hv with (eq | mem) | lt
        · exact (vn eq).elim
        · exact Or.inl mem
        · exact Or.inr (by simpa [last, vn, ne] using lt)

theorem Steps.restore (run : Steps E (lock P ts) A B) (ord : Perfect E B r)
    (fits : Fits E P B r ts) : ∃ a, Perfect E A a ∧ Fits E P A a ts := by
  induction run generalizing r with
  | refl => exact ⟨_, ord, fits⟩
  | add _ free _ ok ih => exact ih (ord.restore ok) (fits.restore free)

theorem pass_sound (seed : ∃ r, Perfect E ∅ r) (check : Pass E P A ts) :
    ∃ r, Perfect E A r ∧ Fits E P A r ts := by
  induction ts generalizing A with
  | nil =>
    obtain ⟨r, ord⟩ := seed
    refine ⟨r, ⟨ord.inj, ?_⟩, trivial⟩
    intro u v w _ _ _
    exact ord.clique u v w (by simp) (by simp) (by simp)
  | cons t ts ih =>
    rw [Pass] at check
    obtain ⟨free, B, run, _, _, path, ok, rest⟩ := check
    obtain ⟨a, ord, fits⟩ := ih rest
    apply run.restore (ord.restore ok)
    rw [Fits]
    refine ⟨?_, path.mono ?_, fits.restore free⟩
    · intro v hv
      have vn : v ≠ t.src := fun eq => free (eq ▸ hv)
      simp [last, vn]
    · exact fun v hv => ⟨Or.inl hv.1, hv.2⟩

theorem pass_complete [Fintype V] (noloop : ∀ v, ¬ E v v) (ord : Perfect E ∅ r)
    (fits : Fits E P ∅ r ts) (safe : ∀ v ∈ lock P ts, v ∉ A) : Pass E P A ts := by
  induction ts generalizing A with
  | nil => trivial
  | cons t ts ih =>
    rw [Fits] at fits
    obtain ⟨lt, path, rest⟩ := fits
    obtain ⟨B, run, sat⟩ := finish E (lock P (t :: ts)) A
    have keep := run.keep safe
    have low : ∀ v ∈ lock P (t :: ts), r t.src ≤ r v := by
      rw [lock]
      rintro v (rfl | hv)
      · exact le_rfl
      · exact le_of_lt (lt v hv)
    have filled := ord.filled noloop sat low
    have before : ∀ v, v ∉ B → E v t.src → r t.src < r v := by
      intro v hv edge
      rcases lt_trichotomy (r t.src) (r v) with h | h | h
      · exact h
      · exact (noloop t.src ((ord.inj h).symm ▸ edge)).elim
      · exact (hv (filled v h)).elim
    rw [Pass]
    refine ⟨fun h => (lt_irrefl _ (lt _ h)), B, run, sat,
      keep _ (by rw [lock]; exact Or.inl rfl), path.mono ?_, ?_, ih rest ?_⟩
    · rintro v ⟨(mem | smaller), good⟩
      · exact (Set.notMem_empty _ mem).elim
      · exact ⟨filled _ smaller, good⟩
    · intro v w hv hw ev ew
      exact ord.clique _ _ _ (by simp) (by simp) (by simp)
        (before _ hv ev) (before _ hw ew) ev ew
    · intro v hv
      rintro (eq | mem)
      · exact lt_irrefl _ (lt _ (eq ▸ hv))
      · exact keep _ (by rw [lock]; exact Or.inr hv) mem

theorem pass_iff [Fintype V] (noloop : ∀ v, ¬ E v v) (seed : ∃ r, Perfect E ∅ r) :
    Pass E P ∅ ts ↔ ∃ r, Perfect E ∅ r ∧ Fits E P ∅ r ts :=
  ⟨pass_sound seed, fun ⟨_, ord, fits⟩ =>
    pass_complete noloop ord fits (fun _ _ h => h)⟩

end Mec.CtfMec.CutPeel
#print axioms Mec.CtfMec.CutPeel.Steps.least
#print axioms Mec.CtfMec.CutPeel.finish
#print axioms Mec.CtfMec.CutPeel.Steps.unique
#print axioms Mec.CtfMec.CutPeel.Walk.mono
#print axioms Mec.CtfMec.CutPeel.Perfect.filled
#print axioms Mec.CtfMec.CutPeel.Perfect.restore
#print axioms Mec.CtfMec.CutPeel.Fits.restore
#print axioms Mec.CtfMec.CutPeel.Steps.restore
#print axioms Mec.CtfMec.CutPeel.pass_sound
#print axioms Mec.CtfMec.CutPeel.pass_complete
#print axioms Mec.CtfMec.CutPeel.pass_iff
#print axioms Mec.CtfMec.CutPeel.Steps.keep
