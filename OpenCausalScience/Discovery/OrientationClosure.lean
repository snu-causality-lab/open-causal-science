module
public import Std

/-! # Refinement of partial endpoint marks

An orientation rule proposes definite marks on a fixed skeleton. Its
soundness means that completing the marks does not remove any admissible
fully marked graph. These lemmas compose such updates and state the
extra condition needed to conclude that every invariant mark is fixed.
-/

namespace OpenCausalScience.Discovery.OrientationClosure

@[expose] public section

abbrev Marks (Endpoint : Type) := Endpoint → Bool
abbrev PartialMarks (Endpoint : Type) := Endpoint → Option Bool

variable {Endpoint : Type}

def Matches (p : PartialMarks Endpoint) (g : Marks Endpoint) : Prop :=
  ∀ e b, p e = some b → g e = b

structure SoundRefinement (admissible : Marks Endpoint → Prop)
    (before after : PartialMarks Endpoint) : Prop where
  retains : ∀ e b, before e = some b → after e = some b
  sound : ∀ g, admissible g → Matches before g → Matches after g

theorem SoundRefinement.matches_iff {admissible : Marks Endpoint → Prop}
    {before after : PartialMarks Endpoint} (update : SoundRefinement admissible before after)
    {g : Marks Endpoint} (valid : admissible g) :
    Matches after g ↔ Matches before g :=
  ⟨fun hm e b mark => hm e b (update.retains e b mark), update.sound g valid⟩

inductive SoundRun (admissible : Marks Endpoint → Prop) :
    PartialMarks Endpoint → PartialMarks Endpoint → Prop where
  | initial (p : PartialMarks Endpoint) : SoundRun admissible p p
  | step {p q r : PartialMarks Endpoint} :
      SoundRun admissible p q → SoundRefinement admissible q r → SoundRun admissible p r

theorem SoundRun.matches_iff {admissible : Marks Endpoint → Prop}
    {before after : PartialMarks Endpoint} (run : SoundRun admissible before after)
    {g : Marks Endpoint} (valid : admissible g) :
    Matches after g ↔ Matches before g := by
  induction run with
  | initial => rfl
  | step _ update ih => exact (update.matches_iff valid).trans ih

def InvariantComplete (admissible : Marks Endpoint → Prop)
    (p : PartialMarks Endpoint) : Prop :=
  ∀ e b, (∀ g, admissible g → Matches p g → g e = b) → p e = some b

/-- For a partial graph with a compatible completion, every invariant
mark is fixed exactly when each circle admits both sorts of completion. -/
theorem invariant_complete_iff_circle_witnesses {admissible : Marks Endpoint → Prop}
    {p : PartialMarks Endpoint} (nonempty : ∃ g, admissible g ∧ Matches p g) :
    InvariantComplete admissible p ↔
      ∀ e, p e = none → ∀ b, ∃ g, admissible g ∧ Matches p g ∧ g e = b := by
  constructor
  · intro complete e circle b
    classical
    by_cases existsMark : ∃ g, admissible g ∧ Matches p g ∧ g e = b
    · exact existsMark
    · exfalso
      have fixed : p e = some (!b) := by
        apply complete e (!b)
        intro g valid compatible
        have different : g e ≠ b :=
          fun same => existsMark ⟨g, valid, compatible, same⟩
        cases h : g e <;> cases b <;> simp_all
      rw [circle] at fixed
      contradiction
  · intro witnesses e b invariant
    cases mark : p e with
    | none =>
        obtain ⟨g, valid, compatible, opp⟩ := witnesses e mark (!b)
        have eqMark := invariant g valid compatible
        cases b <;> simp_all
    | some fixed =>
        obtain ⟨g, valid, compatible⟩ := nonempty
        have agree := (compatible e fixed mark).symm.trans (invariant g valid compatible)
        simp [agree]

end
end OpenCausalScience.Discovery.OrientationClosure
