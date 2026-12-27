module
public import OpenCausalScience.Papers.WangZhou2026.LocalConflict
public import OpenCausalScience.Papers.WangZhou2026.Reset

/-! # Combining the two endpoint witnesses

Wang and Zhou (2026), https://arxiv.org/abs/2612.24476v1, Appendix D.4.
Theorems in this file use Lemmas 19 and 29 as proved in the companion
modules. The local transformation in Lemma 32 and the simultaneous
completion in Lemma 34 remain hypotheses.
-/

namespace OpenCausalScience.Papers.WangZhou2026.TailCompleteness

open WangQinZhou2023.LocalBackgroundKnowledge (PMG)
open TailOnly

@[expose] public section

variable {n : Nat} {R : MarkedGraph n} {P H : PMG n} {B : Knowledge n}
  {C : PMG n → Prop}

theorem circleWitnesses (w : Reset.TailWitnesses R P) (r : Refines P H) :
    LocalConflict.CircleWitnesses R H := by
  intro a b c
  obtain ⟨M, g, t⟩ := w a b (r.original c)
  have adj : H.Adjacent a b := by
    unfold Circle at c
    simp [PMG.Adjacent, c]
  exact ⟨M, g.mag, g.mec, (g.agrees.adjacent a b).mp ((r.skeleton a b).mpr adj), t⟩

/-- Theorem 3 for a sound rule run, assuming the two remaining completion
results and the maximality and equivalence criteria used for the reset. -/
theorem theorem3 (bk : Correct R P B) (run : Run R P B H) (cl : Closed H)
    (bal : P.BalancedArrowheads) (w : Reset.TailWitnesses R P)
    (maxCrit : Reset.MaximalityCriterion n) (eqCrit : Reset.EquivalenceCriterion n)
    (lemma32 : ∀ a (S : Neighbors n), (∀ b, S b → H.Adjacent a b) → (∃ b, J H a S b) →
      ¬ Conflict H a S →
      Valid R P a (Selected P H a S) ∧
        ∃ L, C L ∧ Transform R P a (Selected P H a S) L ∧ CompatibleTails H L)
    (lemma34 : ∀ L, C L → Refines P L → CompatibleTails H L →
      ∃ M, Consistent R L M ∧ ∀ a b, Tail H a b → M.arrowheadAt a b = false) :
    Exact R P B H :=
  TailOnly.theorem3 bk run cl (C := C)
    ⟨LocalConflict.lemma19 (circleWitnesses w (run_sound bk run).refines),
     Reset.lemma29 bal w maxCrit eqCrit, lemma32, lemma34⟩

end
end OpenCausalScience.Papers.WangZhou2026.TailCompleteness
