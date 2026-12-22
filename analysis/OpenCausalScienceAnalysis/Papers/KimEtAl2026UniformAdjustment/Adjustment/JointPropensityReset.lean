import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.FiniteKernels.FiniteKernels

/-! Replace a single outcome kernel by independent noise without changing the
law of any variables in an ancestral set that omits the outcome. -/

namespace NPAdjustment.JointPropensity.Reset

open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open scoped BigOperators

variable {V : Type*} {D : V → Type*} {G : Arrow V} [∀ v, Fintype (D v)] [DecidableEq V]

def noIncomingAt (G : Arrow V) (outcome : V) : Arrow V := fun u v => G u v ∧ v ≠ outcome

def independentOutcome (K : FiniteKernels G D) (outcome : V) (weight : D outcome → ℝ)
    (total : ∑ a, weight a = 1) : FiniteKernels (noIncomingAt G outcome) D where
  probability := Function.update K.probability outcome (fun _ => weight)
  parentLocal := by
    intro v x y agree
    by_cases h : v = outcome
    · subst v
      simp only [Function.update_self]
    · simp only [Function.update_of_ne h]
      exact K.parentLocal v x y (fun u edge => agree u ⟨edge, h⟩)
  normalizes := by
    intro v x
    by_cases h : v = outcome
    · subst v
      simpa only [Function.update_self] using total
    · simp only [Function.update_of_ne h]
      exact K.normalizes v x

@[simp] theorem independentOutcome_outcome (K : FiniteKernels G D) (outcome : V)
    (weight : D outcome → ℝ) (total : ∑ a, weight a = 1) (row : Values D) :
    (independentOutcome K outcome weight total).probability outcome row = weight := by
  simp [independentOutcome]

theorem independentOutcome_other (K : FiniteKernels G D) (outcome : V)
    (weight : D outcome → ℝ) (total : ∑ a, weight a = 1) {v : V} (other : v ≠ outcome)
    (row : Values D) :
    (independentOutcome K outcome weight total).probability v row = K.probability v row := by
  simp only [independentOutcome, Function.update_of_ne other]

theorem independentOutcome_positive (K : FiniteKernels G D) (outcome : V)
    (weight : D outcome → ℝ) (total : ∑ a, weight a = 1)
    (oldPositive : ∀ v row a, 0 < K.probability v row a) (positive : ∀ a, 0 < weight a)
    (v : V) (row : Values D) (a : D v) :
    0 < (independentOutcome K outcome weight total).probability v row a := by
  by_cases h : v = outcome
  · subst v
    rw [independentOutcome_outcome]
    exact positive a
  · rw [independentOutcome_other K outcome weight total h]
    exact oldPositive v row a

private theorem ancestral_with_outcome {outcome : V} {A : Finset V}
    (ancestral : Ancestral G (A : Set V)) :
    Ancestral (noIncomingAt G outcome) ((A ∪ {outcome} : Finset V) : Set V) := by
  intro u v link hv
  have hvA : v ∈ A := by
    rcases Finset.mem_union.mp (show v ∈ A ∪ {outcome} from hv) with here | singleton
    · exact here
    · exact (link.2 (Finset.mem_singleton.mp singleton)).elim
  exact Finset.mem_union_left _ (ancestral link.1 hvA)

/-- For a statistic supported on the unchanged ancestral region, the new
outcome has its prescribed independent distribution. This equality is for
the actual finite joint masses of the two DAG kernel systems. -/
theorem independentOutcome_factor_expectation [Fintype V]
    (K : FiniteKernels G D) (outcome : V) (weight : D outcome → ℝ)
    (total : ∑ a, weight a = 1) (acyclic : ∀ v, ¬ Directed G v v)
    (A : Finset V) (ancestral : Ancestral G (A : Set V)) (outside : outcome ∉ A)
    (f : Values D → ℝ) (fLocal : Local A f) (g : D outcome → ℝ) (x : Values D) :
    (∑ row, (independentOutcome K outcome weight total).joint Finset.univ row *
      (f row * g (row outcome))) =
      (∑ row, K.joint Finset.univ row * f row) * (∑ a, weight a * g a) := by
  classical
  let new := independentOutcome K outcome weight total
  have newAcyclic (v : V) : ¬ Directed (noIncomingAt G outcome) v v :=
    fun path => acyclic v (Relation.TransGen.mono (fun _ _ e => e.1) _ _ path)
  have disjoint : Disjoint A ({outcome} : Finset V) := by
    simp [Finset.disjoint_singleton_right, outside]
  have sameFactors (row : Values D) : new.joint A row = K.joint A row := by
    unfold FiniteKernels.joint
    apply Finset.prod_congr rfl
    intro v hv
    exact congrFun (independentOutcome_other K outcome weight total
      (fun eq => outside (eq ▸ hv)) row) (row v)
  have newFactors (row : Values D) :
      new.joint (A ∪ {outcome}) row = K.joint A row * weight (row outcome) := by
    calc
      _ = new.joint A row * new.probability outcome row (row outcome) := by
        simp only [FiniteKernels.joint, Finset.prod_union disjoint, Finset.prod_singleton]
      _ = _ := by rw [sameFactors, independentOutcome_outcome]
  have gLocal : Local ({outcome} : Finset V) (fun row : Values D => g (row outcome)) := by
    intro _ _ agree
    exact congrArg g (agree outcome (by simp))
  have ftest : Local (A ∪ {outcome}) (fun row => f row * g (row outcome)) :=
    (fLocal.mono (fun _ h => Finset.mem_union_left _ h)).mul
      (gLocal.mono (fun _ h => Finset.mem_union_right _ h))
  have newExpectation :
      (∑ row, new.joint Finset.univ row * (f row * g (row outcome))) =
      sumOver (A ∪ {outcome})
        (fun row => new.joint (A ∪ {outcome}) row * (f row * g (row outcome))) x := by
    have h := new.marginalize_ancestral newAcyclic
      (A := A ∪ {outcome}) (C := ∅) (S := Finset.univ)
      (ancestral_with_outcome ancestral) (by simp) (Finset.subset_univ _) _ ftest x
    rw [sumOver_complement] at h
    simpa [Agrees] using h
  have oldExpectation : (∑ row, K.joint Finset.univ row * f row) =
      sumOver A (fun row => K.joint A row * f row) x := by
    have h := K.marginalize_ancestral acyclic (A := A) (C := ∅) (S := Finset.univ)
      ancestral (by simp) (Finset.subset_univ _) f fLocal x
    rw [sumOver_complement] at h
    simpa [Agrees] using h
  have leftLocal : Local A (fun row => K.joint A row * f row) :=
    (K.joint_local ancestral).mul fLocal
  have rightLocal : Local ({outcome} : Finset V) (fun row : Values D =>
      weight (row outcome) * g (row outcome)) := by
    intro _ _ agree
    exact congrArg (fun a => weight a * g a) (agree outcome (by simp))
  have split := sumOver_mul_of_local (C := ∅) disjoint (by simp) (by simp)
    (by simpa using leftLocal) (by simpa using rightLocal) x
  change (∑ row, new.joint Finset.univ row * (f row * g (row outcome))) = _
  rw [newExpectation, oldExpectation]
  calc
    _ = sumOver (A ∪ {outcome})
        (fun row => (K.joint A row * f row) * (weight (row outcome) * g (row outcome))) x := by
      congr 1
      funext row
      rw [newFactors]
      ring
    _ = sumOver A (fun row => K.joint A row * f row) x *
        sumOver {outcome} (fun row => weight (row outcome) * g (row outcome)) x := split
    _ = _ := by rw [sumOver_singleton]; simp only [Function.update_self]

end NPAdjustment.JointPropensity.Reset

#print axioms NPAdjustment.JointPropensity.Reset.independentOutcome_positive
#print axioms NPAdjustment.JointPropensity.Reset.independentOutcome_factor_expectation
