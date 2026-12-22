import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteModelAdmission
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteParentMarkov
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityCommonWitness
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityRelabel
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointParityFiniteLaw

namespace NPAdjustment.JointCommonModel

open MeasureTheory ProbabilityTheory
open CtfLean.BowDownward CtfLean.MSeparation CtfLean.WorldTerms
open OpenCausalScience.Probability Adjustment.GlobalMarkov
open NPAdjustment.GlobalMarkovLink NPAdjustment.JointObservedVariance
open NPAdjustment.JointFullGraphCharacterization NPAdjustment.JointFiniteParentMarkov
open NPAdjustment.JointFiniteMeasure NPAdjustment.JointFiniteProxy
open NPAdjustment.OrdinaryProjectionAdapter (dag)
open NPAdjustment.JointGraphMoves
open NPAdjustment.HiddenTerminalCuts (Subset)
open NPAdjustment.JointPropensity.Relabel (coordinateRecord)
open NPAdjustment.JointPropensity.Circuit
open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open scoped BigOperators Classical

variable {n : ℕ} {edge : Rel (Fin n)} {seen A : Fin n → Prop} {y : Fin n}
  {setup : Setup edge seen A y} {label : Fin n → Type}

private noncomputable def vertices (Q : Fin n → Prop) : Finset (Fin n) := Finset.univ.filter Q

private theorem in_vertices {Q : Fin n → Prop} {i : Fin n} : i ∈ vertices Q ↔ Q i := by
  simp [vertices]

private noncomputable def indexed (Q : Fin n → Prop) : {i : Fin n // i ∈ vertices Q} ≃ Subtype Q :=
  Equiv.subtypeEquivRight (fun _ => in_vertices)

private noncomputable def sameNames (Q : Fin n → Prop) (E : Fin n → Type) :
    Partial E (vertices Q) ≃ JointAction Q E where
  toFun a i := a ((indexed Q).symm i)
  invFun a i := a (indexed Q i)
  left_inv a := by funext i; rfl
  right_inv a := by funext i; rfl

private theorem partition_same {E : Fin n → Type} [∀ v, MeasurableSpace (E v)] (Q : Fin n → Prop)
    (u v : Values E) :
    coordinateRecord (vertices Q) u = coordinateRecord (vertices Q) v ↔
      obs (fun i (row : Values E) => row i) Q u = obs (fun i (row : Values E) => row i) Q v := by
  constructor
  · intro h
    funext i
    exact congrFun h ⟨i.val, in_vertices.mpr (mask_true.mp i.property)⟩
  · intro h
    funext i
    exact congrFun h ⟨i.val, mask_true.mpr (in_vertices.mp i.property)⟩

private theorem finite_positive_cells {D : Fin n → Type} [∀ v, Fintype (D v)]
    [∀ v, MeasurableSpace (D v)] (mass : Mass (Values D)) :
    PositiveCells setup mass (fun i row => row i) := by
  intro z a u
  let w : Values D := fun i => if h : A i then a ⟨i, mask_true.mpr h⟩ else u i
  have hA : obs (fun i (row : Values D) => row i) A w = a := by
    funext i
    change w i.val = a i
    simp [w, mask_true.mp i.property]
  have hZ : obs (fun i (row : Values D) => row i) z.val w =
      obs (fun i (row : Values D) => row i) z.val u := by
    funext i
    change w i.val = u i.val
    have hi : z.val i.val := mask_true.mp i.property
    have ha : ¬ A i.val := fun ha => Setup.no_source_in_adjustment z.property i.val ha hi
    simp [w, ha]
  unfold cellMass
  apply lt_of_lt_of_le (mass.positive w)
  have hsingle := Finset.single_le_sum (f := fun row =>
    if obs (fun i (r : Values D) => r i) A row = a ∧
      obs (fun i (r : Values D) => r i) z.val row = obs (fun i (r : Values D) => r i) z.val u
      then mass.prob row else 0)
    (fun r _ => by split <;> first | exact (mass.positive r).le | exact le_rfl)
    (Finset.mem_univ w)
  simpa only [hA, hZ, and_self, ite_true] using hsingle

/-- An active path makes the fine design strictly worse under a law
admitted to the same common model. -/
theorem strict_nested_propensity [∀ v, Fintype (label v)]
    (two : ∀ v, A v → Bool ↪ label v)
    (coarse fine : ValidDesign edge seen A y) (sub : ∀ v, coarse.val v → fine.val v)
    (active : ∃ a, A a ∧ ∃ d, (fine.val d ∧ ¬ coarse.val d) ∧ ActiveWalk (dag edge) coarse.val a d)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0) :
    ∃ law : Law setup label, loss coeff law coarse < loss coeff law fine := by
  classical
  let g : Graph (Fin n) := ⟨edge, setup.rank, setup.ranked⟩
  let extra := fun i => fine.val i ∧ ¬ coarse.val i
  let as := vertices A
  let cs := vertices coarse.val
  let ds := vertices extra
  have disjointAZ : Disjoint as cs := Finset.disjoint_left.mpr (fun i a z =>
    Setup.no_source_in_adjustment coarse.property i (in_vertices.mp a) (in_vertices.mp z))
  have disjointAB : Disjoint as ds := Finset.disjoint_left.mpr (fun i a d =>
    Setup.no_source_in_adjustment fine.property i (in_vertices.mp a) (in_vertices.mp d).1)
  have disjointZB : Disjoint cs ds := Finset.disjoint_left.mpr (fun _ z d =>
    (in_vertices.mp d).2 (in_vertices.mp z))
  have notDesc (v : Fin n) (hv : v ∈ as ∪ cs ∪ ds) : ¬ Reach edge y v := by
    intro path
    have old : Ancestor edge y v := by
      clear hv
      induction path with
      | refl => exact .refl _
      | tail _ h ih => exact .tail ih h
    rcases Finset.mem_union.mp hv with hz | hd
    · rcases Finset.mem_union.mp hz with ha | hc
      · exact setup.outcome_no_treated_descendant (in_vertices.mp ha) old
      · exact setup.outcome_no_adjusted_descendant coarse.property (in_vertices.mp hc) old
    · exact setup.outcome_no_adjusted_descendant fine.property (in_vertices.mp hd).1 old
  have walk : ∃ a ∈ as, ∃ d ∈ ds,
      ActiveWalk (NPAdjustment.DagAdjustmentCompletion.dagView g.parent) (fun i => i ∈ cs) a d := by
    obtain ⟨a, ha, d, hd, p⟩ := active
    have equiv : (fun i => i ∈ cs) = coarse.val := funext (fun _ => propext in_vertices)
    exact ⟨a, in_vertices.mpr ha, d, in_vertices.mpr hd, equiv.symm ▸ p⟩
  obtain ⟨a, ha⟩ := nonzero
  obtain ⟨k, kernels, positive, read, readInj, cmp⟩ := strict_common_score_of_active_connection (g := g) as cs ds label
    (fun v h => two v (in_vertices.mp h)) disjointAZ disjointAB disjointZB y notDesc walk
    (coeff ∘ sameNames A label) ⟨(sameNames A label).symm a, by simp [ha]⟩
  let D := witnessDomain as label k
  let : ∀ v, MeasurableSpace (D v) := fun _ => ⊤
  let : ∀ v, DiscreteMeasurableSpace (D v) := fun _ => inferInstance
  let : ∀ v, StandardBorelSpace (D v) := fun _ => inferInstance
  let base : Values D := fun i =>
    if h : i ∈ as then witnessTreatment as label k i h (two i (in_vertices.mp h)) false
    else witnessNonTreatment as label k i h (fun _ => false, fun _ => false)
  let : ∀ v, Nonempty (D v) := fun v => ⟨base v⟩
  have acyclic (v : Fin n) : ¬ Directed edge v v := by
    intro p
    have increases {i j : Fin n} (path : Directed edge i j) : setup.rank i < setup.rank j := by
      induction path with
      | single h => exact setup.ranked h
      | tail _ h ih => exact ih.trans (setup.ranked h)
    exact (Nat.lt_irrefl _) (increases p)
  let mass := massOfKernels kernels acyclic positive base
  let X := fun i (row : Values D) => row i
  let names : ∀ i : Subtype A, D i.val ≃ label i.val := fun i => by
    unfold D witnessDomain
    rw [ite_eq_left (in_vertices.mpr i.property)]
  let factorizes := parent_kernel_law kernels setup.rank setup.ranked acyclic positive base
  let law := Law.ofPositiveFinite mass factorizes (measurable_of_countable read) readInj names
    (finite_positive_cells (setup := setup) mass)
  refine ⟨law, ?_⟩
  rw [show loss coeff law coarse = _ from finite_loss_eq mass factorizes _ readInj names _ coarse coeff,
    show loss coeff law fine = _ from finite_loss_eq mass factorizes _ readInj names _ fine coeff]
  have coarseEq := NPAdjustment.JointParity.finite_variance_same_partition mass.prob (obs X A)
    (coeff ∘ law.actionNames) (read ∘ X y) (obs X coarse.val) (coordinateRecord cs)
    (fun u v => (partition_same coarse.val u v).symm)
  have fineEq := NPAdjustment.JointParity.finite_variance_same_partition mass.prob (obs X A)
    (coeff ∘ law.actionNames) (read ∘ X y) (obs X fine.val)
    (fun row => (coordinateRecord cs row, coordinateRecord ds row)) (by
      intro u v
      constructor
      · intro all
        refine Prod.ext ?_ ?_
        · funext i
          exact congrFun all ⟨i.val, mask_true.mpr (sub i.val (in_vertices.mp i.property))⟩
        · funext i
          exact congrFun all ⟨i.val, mask_true.mpr (in_vertices.mp i.property).1⟩
      · intro both
        funext i
        by_cases inside : coarse.val i.val
        · exact congrFun (congrArg Prod.fst both) ⟨i.val, in_vertices.mpr inside⟩
        · exact congrFun (congrArg Prod.snd both) ⟨i.val, in_vertices.mpr ⟨mask_true.mp i.property, inside⟩⟩)
  rw [coarseEq, fineEq]
  let coeffD : Coords D (mask A) → ℝ := coeff ∘ law.actionNames
  change adjustmentVariance mass.prob (obs X A) (coordinateRecord cs) coeffD (read ∘ X y) <
    adjustmentVariance mass.prob (obs X A) (fun row => (coordinateRecord cs row, coordinateRecord ds row))
      coeffD (read ∘ X y)
  let e : Partial D as ≃ Coords D (mask A) :=
    { toFun := fun t i => t ⟨i.val, in_vertices.mpr (mask_true.mp i.property)⟩
      invFun := fun t i => t ⟨i.val, mask_true.mpr (in_vertices.mp i.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have actEq : e ∘ coordinateRecord as = obs X A := rfl
  have nameEq : coeffD ∘ e =
      fun a => (coeff ∘ sameNames A label) (actionAlphabet as label k a) := by
    funext t
    apply congrArg coeff
    funext i
    rfl
  rw [← actEq, ← adjustmentVariance_relabel_action e, ← adjustmentVariance_relabel_action e, nameEq]
  exact cmp

theorem strict_extra_witness [∀ v, Fintype (label v)] (two : ∀ v, A v → Bool ↪ label v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0)
    (z : ValidDesign edge seen A y) (sub : Subset (Setup.rungeSet edge seen A y) z.val)
    (failure : ¬ apart (dag edge) A (removed (Setup.rungeSet edge seen A y) z.val)
      (Setup.rungeSet edge seen A y)) :
    ∃ law : Law setup label, loss coeff law (candidate setup) < loss coeff law z := by
  apply strict_nested_propensity two (candidate setup) z (fun _ member => sub member) _ coeff nonzero
  apply Classical.byContradiction
  intro none
  apply failure
  intro d hd a ha path
  obtain ⟨i, o, inside, active, _⟩ := path
  exact none ⟨a, ha, d, hd, i, o, inside, active⟩

theorem strict_conditionII_witness [∀ v, Fintype (label v)] (two : ∀ v, A v → Bool ↪ label v)
    (coeff : JointAction A label → ℝ) (nonzero : ∃ a, coeff a ≠ 0)
    (failure : ¬ JointConditionI.passesII (Setup.projected edge seen) A y) :
    ∃ law : Law setup label,
      loss coeff law ⟨Setup.ssrSet edge seen A y, setup.ssr_full_valid⟩ < loss coeff law (candidate setup) := by
  exact strict_nested_propensity two ⟨Setup.ssrSet edge seen A y, setup.ssr_full_valid⟩ (candidate setup)
    (fun _ member => JointAdjustmentCandidates.ssr_subset_runge _ _ _ member)
    (setup.conditionII_failure_active_connection failure).1
    coeff nonzero

end NPAdjustment.JointCommonModel

#print axioms NPAdjustment.JointCommonModel.strict_nested_propensity
#print axioms NPAdjustment.JointCommonModel.strict_extra_witness
#print axioms NPAdjustment.JointCommonModel.strict_conditionII_witness
