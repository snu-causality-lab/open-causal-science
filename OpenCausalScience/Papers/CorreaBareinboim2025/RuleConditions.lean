module
public import OpenCausalScience.Graph.DAG

/-! # Counterfactual calculus with hard interventions

Rule 1 follows from uniqueness after adding clamps that agree with the
current solution. Rule 3 follows by induction on the ancestors in the
graph cut at the retained clamps. Rule 2 uses conditional independence
on a supported cell, represented in cross-product form.
Source: https://causalai.net/r115.pdf (July 2025, Section 3)
-/

namespace OpenCausalScience.Papers.CorreaBareinboim2025.RuleConditions

@[expose] public section

variable {n : Nat} {A : Type}

abbrev World (n : Nat) (A : Type) := Fin n → Option A
abbrev Values (n : Nat) (A : Type) := Fin n → A

structure Equations (G : DAG n) (A : Type) where
  update : Fin n → Values n A → A
  parents_only : ∀ v xs ys,
    (∀ u, G.edge u v = true → xs u = ys u) → update v xs = update v ys

def Solves {G : DAG n} (F : Equations G A) (world : World n A)
    (values : Values n A) : Prop :=
  ∀ v, values v = (world v).getD (F.update v values)

/-- Reflexive ancestors with all arrows into retained clamp vertices cut. -/
inductive Relevant (G : DAG n) (retained : World n A) : Fin n → Fin n → Prop
  | self (target) : Relevant G retained target target
  | parent {u v target} : retained v = none → G.edge u v = true →
      Relevant G retained v target → Relevant G retained u target

theorem solutions_agree_on_relevant {G : DAG n} (F : Equations G A)
    (retained other : World n A) (target : Fin n)
    (first second : Values n A) (solvesFirst : Solves F retained first)
    (solvesSecond : Solves F other second)
    (sameClamps : ∀ v, Relevant G retained v target → other v = retained v) :
    first target = second target := by
  have agree : ∀ r v, G.rank v = r → Relevant G retained v target → first v = second v := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro v rank relevant
      rw [solvesFirst v, solvesSecond v, sameClamps v relevant]
      cases fixed : retained v with
      | some x => rfl
      | none =>
        simp only [Option.getD]
        apply F.parents_only
        intro u arrow
        exact ih (G.rank u) (rank ▸ G.edge_increases u v arrow) u rfl
          (.parent fixed arrow relevant)
  exact agree (G.rank target) target rfl (.self _)

theorem consistency_add_clamps {G : DAG n} (F : Equations G A)
    (original added : World n A) (first second : Values n A)
    (solvesOriginal : Solves F original first) (solvesAdded : Solves F added second)
    (clamps : ∀ v, added v = original v ∨ added v = some (first v)) :
    first = second := by
  have solves : Solves F added first := by
    intro v
    rcases clamps v with unchanged | matched
    · rw [unchanged]
      exact solvesOriginal v
    · simp [matched]
  funext target
  exact solutions_agree_on_relevant F added added target first second solves solvesAdded
    (fun _ _ => rfl)

theorem exclusion_remove_clamps {G : DAG n} (F : Equations G A)
    (retained extended : World n A) (target : Fin n)
    (first second : Values n A) (solvesRetained : Solves F retained first)
    (solvesExtended : Solves F extended second)
    (outsideAncestors : ∀ v, extended v ≠ retained v → ¬ Relevant G retained v target) :
    first target = second target := by
  apply solutions_agree_on_relevant F retained extended target first second solvesRetained solvesExtended
  intro v relevant
  by_cases equal : extended v = retained v
  · exact equal
  · exact (outsideAncestors v equal relevant).elim

theorem independence_remove_evidence
    (outcomeEvidence allEvidence outcomeGiven given : Rat)
    (allSupported : 0 < allEvidence) (givenSupported : 0 < given)
    (independent : outcomeEvidence * given = outcomeGiven * allEvidence) :
    outcomeEvidence / allEvidence = outcomeGiven / given := by
  have scaled : (outcomeEvidence / allEvidence) * given = outcomeGiven := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.mul_comm _ given, ← Rat.mul_assoc, independent,
      Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt allSupported), Rat.mul_one]
  calc
    outcomeEvidence / allEvidence =
        ((outcomeEvidence / allEvidence) * given) / given :=
      (Rat.mul_div_cancel (Rat.ne_of_gt givenSupported)).symm
    _ = outcomeGiven / given := by rw [scaled]

end
end OpenCausalScience.Papers.CorreaBareinboim2025.RuleConditions
