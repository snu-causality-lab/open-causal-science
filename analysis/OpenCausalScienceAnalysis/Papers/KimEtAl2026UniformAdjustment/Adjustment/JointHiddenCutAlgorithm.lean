import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointHiddenCutExecutable

namespace NPAdjustment.JointHiddenCut

open CtfLean.BowDownward
open NPAdjustment.HiddenTerminalCuts NPAdjustment.JointTerminalCuts
open NPAdjustment.JointFullGraphCharacterization
open NPAdjustment.OrdinaryProjectionAdapter (dag projection)
open NPAdjustment.JointOutcomeBoundary (roots)
open NPAdjustment.JointCommonModel (JointAction)
open scoped NPAdjustment.JointCutDecisions NPAdjustment.JointHiddenCut

variable {V : Type} [Fintype V] [DecidableEq V]
  {e : Rel V} {obs A : V → Prop} {y a : V}
  [DecidableRel e] [DecidablePred obs] [DecidablePred A]

/-- Search all hidden cuts for a graph in the proper-path scope of the paper. -/
def run (ha : A a) (seenA : ∀ v, A v → obs v) (seenY : obs y)
    (notA : ¬ A y) : Option (Finset V) :=
  runProper (e := e) ha (standardSpace ha seenA seenY notA)

theorem run_refines (ha : A a) (seenA : ∀ v, A v → obs v)
    (seenY : obs y) (notA : ¬ A y) :
    (run (e := e) ha seenA seenY notA).map asMask = result e obs A y a ha :=
  runProper_refines ha _

theorem run_none_of_infeasible (ha : A a) (seenA : ∀ v, A v → obs v)
    (seenY : obs y) (notA : ¬ A y) (root : roots (dag e) A y y)
    (rank : V → ℕ) (ranked : ∀ {u v}, e u v → rank u < rank v)
    (infeasible : ¬ ∃ Z, observedValid e obs A y Z) :
    run (e := e) ha seenA seenY notA = none := by
  classical
  suffices (run (e := e) ha seenA seenY notA).map asMask = none by simpa using this
  rw [run_refines ha seenA seenY notA, result_none_iff]
  intro accepted
  obtain ⟨⟨Z, valid⟩, _, _⟩ := (accepts_iff ha rank ranked seenA seenY root).mp accepted
  exact infeasible ⟨Z, valid⟩

section Output

open NPAdjustment.JointCommonModel (JointAction)

variable {n : ℕ} {G : Rel (Fin n)} {S B : Fin n → Prop} {out pick : Fin n}
  [DecidableRel G] [DecidablePred S] [DecidablePred B]
  {label : Fin n → Type} [∀ v, Fintype (label v)]

def Least (optimal : (Fin n → Prop) → Prop) (Z : Fin n → Prop) : Prop :=
  optimal Z ∧ ∀ W, optimal W → Subset Z W

private theorem compare_result {R : Option (Fin n → Prop)} {C : Fin n → Prop}
    {accept : Prop} [Decidable accept] {optimal : (Fin n → Prop) → Prop}
    (shape : R = if accept then some C else none)
    (accepted_iff : accept ↔ optimal C)
    (contains : ∀ W, optimal W → accept ∧ Subset C W) :
    (∀ Z, R = some Z ↔ Least optimal Z) ∧ (R = none ↔ ¬ ∃ Z, optimal Z) := by
  by_cases h : accept
  · have opt := accepted_iff.mp h
    simp only [shape, ite_eq_left h, Option.some.injEq, reduceCtorEq, false_iff]
    constructor
    · intro Z
      constructor
      · intro eq
        subst Z
        exact ⟨opt, fun W hW => (contains W hW).2⟩
      · rintro ⟨optZ, least⟩
        funext v
        exact propext ⟨fun h => (contains Z optZ).2 h, fun h => least C opt h⟩
    · exact fun h => h ⟨C, opt⟩
  · simp only [shape, ite_eq_right h, reduceCtorEq, false_iff, true_iff]
    exact ⟨fun Z hZ => h (contains Z hZ.1).1, fun ⟨Z, hZ⟩ => h (contains Z hZ).1⟩

/-- Returning a set is equivalent to returning the inclusion-least
uniform optimum. Returning none is equivalent to there being no optimum. -/
theorem proper_contrast_output (s : Setup G S B out) (ha : B pick)
    (two : ∀ v, B v → Bool ↪ label v) (coeff : JointAction B label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    let run := (run (e := G) ha s.sourcesObserved s.targetObserved s.target_not_source).map asMask
    let optimal := fun Z => ∃ hZ : observedValid G S B out Z,
      JointCommonModel.UniformContrast s coeff ⟨Z, hZ⟩
    (∀ Z, run = some Z ↔ Least optimal Z) ∧ (run = none ↔ ¬ ∃ Z, optimal Z) := by
  classical
  intro R optimal
  have shape := run_refines (e := G) ha s.sourcesObserved s.targetObserved s.target_not_source
  have accept := accepts_iff ha s.rank (fun {_ _} h => s.ranked h)
    s.sourcesObserved s.targetObserved s.targetRoot
  let C := Setup.rungeSet G S B out
  have own : observedValid G S B out C := s.runge_full_valid
  have contains (Z : Fin n → Prop) (h : optimal Z) : Accepts G S B out pick ha ∧ Subset C Z := by
    obtain ⟨valid, best⟩ := h
    obtain ⟨member, first, second⟩ := (JointCommonModel.uniformly_optimal_contrast_iff
      s two coeff nonzero ⟨Z, valid⟩).mp best
    exact ⟨accept.mpr ⟨⟨Z, valid⟩, first, second⟩, member.1⟩
  apply compare_result (by exact shape) _ contains
  exact ⟨fun accepted =>
    let both := (accept.mp accepted).2
    ⟨own, JointCommonModel.candidate_uniform_contrast s both.1 both.2 coeff⟩,
    fun best => (contains C best).1⟩

theorem proper_means_output (s : Setup G S B out) (ha : B pick)
    (two : ∀ v, B v → Bool ↪ label v) :
    let run := (run (e := G) ha s.sourcesObserved s.targetObserved s.target_not_source).map asMask
    let optimal := fun Z => ∃ hZ : observedValid G S B out Z,
      JointCommonModel.UniformMeans (label := label) s ⟨Z, hZ⟩
    (∀ Z, run = some Z ↔ Least optimal Z) ∧ (run = none ↔ ¬ ∃ Z, optimal Z) := by
  classical
  let action : JointAction B label := fun v => two v.val v.property false
  let coeff (b : JointAction B label) : ℝ := if b = action then 1 else 0
  have nonzero : ∃ a, coeff a ≠ 0 := ⟨action, by simp [coeff]⟩
  have same (z : JointCommonModel.ValidDesign G S B out) :
      JointCommonModel.UniformContrast s coeff z = JointCommonModel.UniformMeans (label := label) s z :=
    propext ((JointCommonModel.uniformly_optimal_contrast_iff s two coeff nonzero z).trans
      (JointCommonModel.uniformly_optimal_means_iff s two z).symm)
  simpa only [same] using proper_contrast_output s ha two coeff nonzero

end Output

end NPAdjustment.JointHiddenCut
