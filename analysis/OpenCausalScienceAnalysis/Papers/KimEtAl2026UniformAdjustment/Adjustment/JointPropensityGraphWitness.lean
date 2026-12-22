import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityEncodedDependence

/-! The active-path construction from an arbitrary joint graphical
connection to a positive finite DAG law, at prescribed treatment alphabets. -/

namespace NPAdjustment.JointPropensity.Circuit

open CtfLean.BowDownward CtfLean.MSeparation CtfLean.WorldTerms SequentialAdjustment
open NPAdjustment.JointPropensity.Normalize NPAdjustment.JointPropensity.Trail
open NPAdjustment.DagAdjustmentCompletion (dagView)
open scoped BigOperators Classical

variable {V : Type} {g : Graph V} [Fintype V] [DecidableEq V]

abbrev TrailBlock (n : ℕ) := block (Fin (n + 1)) (Fin n)

noncomputable def witnessDomain (A : Finset V) (Alphabet : V → Type) (n : ℕ) (v : V) : Type :=
  if v ∈ A then Alphabet v else TrailBlock n

noncomputable instance witnessDomainFintype (A : Finset V) (Alphabet : V → Type)
    [∀ v, Fintype (Alphabet v)] (n : ℕ) (v : V) : Fintype (witnessDomain A Alphabet n v) := by
  unfold witnessDomain
  split <;> infer_instance

noncomputable def witnessNonTreatment (A : Finset V) (Alphabet : V → Type)
    (n : ℕ) (v : V) (h : v ∉ A) : TrailBlock n ≃ witnessDomain A Alphabet n v := by
  unfold witnessDomain
  rw [ite_eq_right h]

noncomputable def witnessTreatment (A : Finset V) (Alphabet : V → Type)
    (n : ℕ) (v : V) (h : v ∈ A) (two : Bool ↪ Alphabet v) : Bool ↪ witnessDomain A Alphabet n v := by
  unfold witnessDomain
  rw [ite_eq_left h]
  exact two

/-- Graphical connection to the treatment set is witnessed by a genuinely
positive finite DAG law with the exact prescribed treatment alphabets, and
an observed conditional association between the two full records. -/
theorem positive_dependence_of_active_connection
    (A Z B : Finset V) (Alphabet : V → Type) [∀ v, Fintype (Alphabet v)]
    (twoTreatment : ∀ v ∈ A, Bool ↪ Alphabet v)
    (disjointAZ : ∀ v, v ∈ A → v ∉ Z) (disjointAB : ∀ v, v ∈ B → v ∉ A)
    (disjointZB : ∀ v, v ∈ B → v ∉ Z)
    (active : ∃ a ∈ A, ∃ b ∈ B, ActiveWalk (dagView g.parent) (fun v => v ∈ Z) a b) :
    ∃ n : ℕ, ∃ K : FiniteKernels g.parent (witnessDomain A Alphabet n),
      (∀ v row b, 0 < K.probability v row b) ∧
      ∃ z : FiniteRecord (witnessDomain A Alphabet n) Z,
        ∃ d : FiniteRecord (witnessDomain A Alphabet n) B,
          ∃ a : FiniteRecord (witnessDomain A Alphabet n) A,
            Smoothing.eventMass K (fun row => record Z row = z ∧ record B row = d ∧ record A row = a) *
              Smoothing.eventMass K (fun row => record Z row = z) ≠
            Smoothing.eventMass K (fun row => record Z row = z ∧ record B row = d) *
              Smoothing.eventMass K (fun row => record Z row = z ∧ record A row = a) := by
  obtain ⟨a, ha, b, hb, path⟩ := active
  obtain ⟨chosen, i, o, inside, hc, normalized⟩ := active_from_treatments (disjointAB b hb)
    ⟨a, ha, path⟩
  have chosenOutside : chosen ∉ Z := disjointAZ chosen hc
  let cut := cutGraph g (fun v => v ∈ A) chosen i
  have cutActive : ActiveWalk (dagView cut.parent) (fun v => v ∈ Z) chosen b :=
    ⟨i, o, inside, normalized⟩
  obtain ⟨reports, routed⟩ := active_walk_routed cutActive chosenOutside (disjointZB b hb)
  obtain ⟨layout⟩ := numbered_of_routed routed
  refine ⟨reports.length, ?_⟩
  exact layout.positive_recorded_dependence A Z B disjointAZ hc hb (disjointAB b hb)
    (disjointZB b hb) (witnessNonTreatment A Alphabet reports.length)
    (fun v h => witnessTreatment A Alphabet reports.length v h (twoTreatment v h))

end NPAdjustment.JointPropensity.Circuit

#print axioms NPAdjustment.JointPropensity.Circuit.positive_dependence_of_active_connection
