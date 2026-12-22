import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityGraphWitness
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityActualDefeat

/-! The general strict propensity witness for a finite-coordinate treatment
vector. The full DAG has an actual positive law yielding strictly worse
fine adjustment for each prescribed nonzero contrast. -/

namespace NPAdjustment.JointPropensity.Circuit

open CtfLean.BowDownward CtfLean.MSeparation CtfLean.WorldTerms
open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open NPAdjustment.DagAdjustmentCompletion (dagView)
open NPAdjustment.JointPropensity.Relabel (coordinateRecord)
open scoped BigOperators Classical

variable {V : Type} {g : Graph V} [Fintype V] [DecidableEq V]

noncomputable def actionAlphabet (A : Finset V) (Alphabet : V → Type) (n : ℕ) :
    Partial (witnessDomain A Alphabet n) A ≃ Partial Alphabet A :=
  Equiv.piCongrRight fun v => by
    unfold witnessDomain
    rw [ite_eq_left v.property]

omit [Fintype V] [DecidableEq V] in
private theorem rank_increases {u v : V} (path : Directed g.parent u v) : g.rank u < g.rank v := by
  induction path with
  | single arrow => exact g.parentBefore arrow
  | tail _ arrow ih => exact ih.trans (g.parentBefore arrow)

omit [Fintype V] [DecidableEq V] in
theorem no_cycle (v : V) : ¬ Directed g.parent v v := fun path => (Nat.lt_irrefl _ (rank_increases path))

private noncomputable def ancestorFinset (s : Finset V) : Finset V :=
  Finset.univ.filter (fun v => ∃ u ∈ s, Reach g.parent v u)

omit [DecidableEq V] in
private theorem in_ancestorFinset {v : V} {s : Finset V} (hv : v ∈ s) :
    v ∈ ancestorFinset (g := g) s := by
  unfold ancestorFinset
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, v, hv, Relation.ReflTransGen.refl⟩

omit [DecidableEq V] in
private theorem ancestorFinset_ancestral (s : Finset V) :
    Ancestral g.parent (ancestorFinset (g := g) s : Set V) := by
  intro v u edge hu
  have h : u ∈ ancestorFinset (g := g) s := hu
  unfold ancestorFinset at h ⊢
  obtain ⟨w, hw, route⟩ := (Finset.mem_filter.mp h).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, route.head edge⟩

private noncomputable def realLabel (T : Type) [Fintype T] (b : T) : ℝ :=
  ((Fintype.equivFin T b).val : ℝ)

private theorem realLabel_injective (T : Type) [Fintype T] : Function.Injective (realLabel T) := by
  intro x y equal
  exact (Fintype.equivFin T).injective (Fin.ext (Nat.cast_injective equal))

/-- A graphically permitted nested comparison whose added covariates are
connected to treatment has an actual strict defeat. Treatment state spaces
are prescribed before the comparison. Non-treatment state spaces are
finite witnesses varied within the manuscript's common model. -/
theorem strict_propensity_witness_of_active_connection
    (A Z B : Finset V) (Alphabet : V → Type) [∀ v, Fintype (Alphabet v)]
    (twoTreatment : ∀ v ∈ A, Bool ↪ Alphabet v)
    (AZ : Disjoint A Z) (AB : Disjoint A B) (ZB : Disjoint Z B)
    (outcome : V) (outcomeOutside : ∀ v ∈ (A ∪ Z ∪ B), ¬ Reach g.parent outcome v)
    (active : ∃ a ∈ A, ∃ b ∈ B, ActiveWalk (dagView g.parent) (fun v => v ∈ Z) a b)
    (coeff : Partial Alphabet A → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ n : ℕ, ∃ witness : FiniteKernels g.parent (witnessDomain A Alphabet n),
      (∀ v row b, 0 < witness.probability v row b) ∧
      ∃ law : TreatmentTable (Partial (witnessDomain A Alphabet n) Z)
        (Partial (witnessDomain A Alphabet n) B) (Partial (witnessDomain A Alphabet n) A),
        ∃ q y : witnessDomain A Alphabet n outcome → ℝ,
          (∑ b, q b = 1) ∧ (∀ b, 0 < q b) ∧ Function.Injective y ∧
          (∀ z d a b, Smoothing.eventMass witness (fun row => coordinateRecord Z row = z ∧
            coordinateRecord B row = d ∧ coordinateRecord A row = a ∧ row outcome = b) =
            law.cell z d a * q b) ∧
          law.independentCoarseVariance (fun a => coeff (actionAlphabet A Alphabet n a)) q y <
            law.independentFineVariance (fun a => coeff (actionAlphabet A Alphabet n a)) q y := by
  obtain ⟨n, lawBefore, positive, z, d, a, determinant⟩ := positive_dependence_of_active_connection
    (g := g) A Z B Alphabet twoTreatment (fun _ hv hz => Finset.disjoint_left.mp AZ hv hz)
    (fun _ hb ha => Finset.disjoint_left.mp AB ha hb)
    (fun _ hb hz => Finset.disjoint_left.mp ZB hz hb) active
  obtain ⟨target, targetNonzero⟩ := nonzero
  let target' := (actionAlphabet A Alphabet n).symm target
  have targetWeight : coeff (actionAlphabet A Alphabet n target') ≠ 0 := by
    simpa [target'] using targetNonzero
  let region := ancestorFinset (g := g) (A ∪ Z ∪ B)
  have outcomeOff : outcome ∉ region := by
    intro inRegion
    obtain ⟨v, hv, reaches⟩ := (Finset.mem_filter.mp inRegion).2
    exact outcomeOutside v hv reaches
  have actObs : A ⊆ region := fun _ h => in_ancestorFinset (Finset.mem_union_left _ (Finset.mem_union_left _ h))
  have coarseObs : Z ⊆ region := fun _ h => in_ancestorFinset (Finset.mem_union_left _ (Finset.mem_union_right _ h))
  have extraObs : B ⊆ region := fun _ h => in_ancestorFinset (Finset.mem_union_right _ h)
  have notTreated : outcome ∉ A := fun h => outcomeOff (actObs h)
  let first : TrailBlock n := (fun _ => false, fun _ => false)
  let second : TrailBlock n := (fun _ => true, fun _ => false)
  have different : first ≠ second := by
    intro eq
    exact Bool.noConfusion (congrArg (fun t : TrailBlock n => t.1 0) eq)
  let base : Values (witnessDomain A Alphabet n) := fun v =>
    if h : v ∈ A then witnessTreatment A Alphabet n v h (twoTreatment v h) false
    else witnessNonTreatment A Alphabet n v h first
  let y := realLabel (witnessDomain A Alphabet n outcome)
  have injective : Function.Injective y := realLabel_injective _
  have nonconstant : ∃ b c, y b ≠ y c := by
    let e := witnessNonTreatment A Alphabet n outcome notTreated
    exact ⟨e first, e second, fun h => different (e.injective (injective h))⟩
  let q : witnessDomain A Alphabet n outcome → ℝ := fun _ => (Fintype.card (witnessDomain A Alphabet n outcome) : ℝ)⁻¹
  have cardPos : (0 : ℝ) < Fintype.card (witnessDomain A Alphabet n outcome) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨base outcome⟩)
  have qtotal : ∑ b, q b = 1 := by simp [q, nsmul_eq_mul, ne_of_gt cardPos]
  have qpos : ∀ b, 0 < q b := fun _ => inv_pos.mpr cardPos
  obtain ⟨witness, fullPositive, law, realized, strict⟩ := actual_strict_defeat_of_recorded_determinant
    lawBefore positive no_cycle A Z B AZ AB ZB region (ancestorFinset_ancestral _) actObs coarseObs extraObs
    outcome outcomeOff q y qtotal qpos nonconstant base z d a target'
    (fun a => coeff (actionAlphabet A Alphabet n a)) targetWeight determinant
  exact ⟨n, witness, fullPositive, law, q, y, qtotal, qpos, injective, realized, strict⟩

end NPAdjustment.JointPropensity.Circuit

#print axioms NPAdjustment.JointPropensity.Circuit.strict_propensity_witness_of_active_connection
