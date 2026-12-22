import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteParentCells
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointFiniteMeasure
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointKernelMarkov

namespace NPAdjustment.JointFiniteParentMarkov

open MeasureTheory ProbabilityTheory Filter
open SequentialAdjustment SequentialAdjustment.Coordinates SequentialAdjustment.Graphical
open NPAdjustment.JointPropensity.Smoothing (eventMass)
open NPAdjustment.JointFiniteMeasure (Mass)
open NPAdjustment.JointFiniteParentCells (parent_cell_factorization)
open scoped BigOperators ENNReal

section FiniteRows

variable {V : Type*} [Fintype V] [DecidableEq V] {D : V → Type*} [∀ v, Fintype (D v)]
  {G : Arrow V}

noncomputable def massOfKernels (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (positive : ∀ v row a, 0 < K.probability v row a) (base : Values D) : Mass (Values D) where
  prob := K.joint Finset.univ
  positive row := by
    unfold FiniteKernels.joint
    exact Finset.prod_pos (fun v _ => positive v row (row v))
  total := K.normalized_joint acyclic base

variable [∀ v, MeasurableSpace (D v)] [∀ v, StandardBorelSpace (D v)] [∀ v, Nonempty (D v)]

omit [∀ (v : V), Nonempty (D v)] in
theorem measure_event_eq (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (positive : ∀ v row a, 0 < K.probability v row a) (base : Values D)
    (event : Values D → Prop) :
    (massOfKernels K acyclic positive base).measure {x | event x} = ENNReal.ofReal (eventMass K event) := by
  classical
  have nonneg (row : Values D) : 0 ≤ if event row then K.joint Finset.univ row else 0 := by
    by_cases member : event row
    · rw [ite_eq_left member]
      exact ((massOfKernels K acyclic positive base).positive row).le
    · simp [member]
  rw [Mass.measure, PMF.toMeasure_apply_fintype, eventMass, ENNReal.ofReal_sum_of_nonneg (fun row _ => nonneg row)]
  apply Finset.sum_congr rfl
  intro row _
  by_cases member : event row <;> simp [member, Mass.pmf, massOfKernels]

omit [∀ (v : V), MeasurableSpace (D v)] [∀ (v : V), StandardBorelSpace (D v)] [∀ (v : V), Nonempty (D v)] in
theorem event_mass_pos_of_member (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (positive : ∀ v row a, 0 < K.probability v row a) (x : Values D)
    {event : Values D → Prop} (member : event x) : 0 < eventMass K event := by
  classical
  apply lt_of_lt_of_le ((massOfKernels K acyclic positive x).positive x)
  unfold eventMass
  have add : ∀ row, 0 ≤ if event row then K.joint Finset.univ row else 0 := by
    intro row
    by_cases here : event row
    · simpa [here, massOfKernels] using ((massOfKernels K acyclic positive x).positive row).le
    · simp [here]
  simpa only [member, ite_true, massOfKernels] using
    (Finset.single_le_sum (f := fun row => if event row then K.joint Finset.univ row else 0)
      (fun row _ => add row) (Finset.mem_univ x))

/-- The actual regular conditional distribution at a realised stratum is the
corresponding finite conditional-probability row of the input CPT. -/
theorem condDistrib_cell_eq {S : Type*} [MeasurableSpace S] [MeasurableSingletonClass S]
    (K : FiniteKernels G D) (acyclic : ∀ v, ¬ Directed G v v)
    (positive : ∀ v row a, 0 < K.probability v row a) (base : Values D) {A : Finset V} {v : V}
    (ancestral : Ancestral G (A : Set V)) (outside : v ∉ A) (parents : ∀ u, G u v → u ∈ A)
    (cov : Values D → S) (covMeasurable : Measurable cov) (covLocal : Local A cov)
    (determinesParents : ∀ {x y}, cov x = cov y → ∀ u, G u v → x u = y u)
    (x : Values D) (label : D v) :
    condDistrib (fun row : Values D => row v) cov (massOfKernels K acyclic positive base).measure
      (cov x) {label} = ENNReal.ofReal (K.probability v x label) := by
  let μ := (massOfKernels K acyclic positive base).measure
  let fibre := fun row : Values D => cov row = cov x
  let p := ENNReal.ofReal (eventMass K fibre)
  have pPos : 0 < p := ENNReal.ofReal_pos.mpr (event_mass_pos_of_member K acyclic positive x (show fibre x from rfl))
  have read : Measurable (fun row : Values D => row v) := measurable_pi_apply v
  have mapMass : μ.map cov {cov x} = p := by
    rw [Measure.map_apply covMeasurable (measurableSet_singleton _)]
    exact measure_event_eq K acyclic positive base fibre
  have mapJoint : μ.map (fun row : Values D => (cov row, row v)) ({cov x} ×ˢ {label}) =
      ENNReal.ofReal (eventMass K (fun row => cov row = cov x ∧ row v = label)) := by
    rw [Measure.map_apply (covMeasurable.prodMk read) ((measurableSet_singleton _).prod (measurableSet_singleton _))]
    exact measure_event_eq K acyclic positive base (fun row => cov row = cov x ∧ row v = label)
  rw [condDistrib_apply_of_ne_zero covMeasurable read (cov x) (mapMass.symm ▸ (ne_of_gt pPos)) {label},
    mapMass, mapJoint, parent_cell_factorization K acyclic ancestral outside parents cov covLocal determinesParents x label]
  have stratumNonneg : 0 ≤ eventMass K fibre := (ENNReal.ofReal_pos.mp pPos).le
  rw [ENNReal.ofReal_mul stratumNonneg, ← mul_assoc, ENNReal.inv_mul_cancel (ne_of_gt pPos) ENNReal.ofReal_ne_top, one_mul]

end FiniteRows

section ParentKernels

open OpenCausalScience OpenCausalScience.Probability Adjustment.GlobalMarkov
open NPAdjustment.GlobalMarkovLink (toDAG toDAG_edge)
open NPAdjustment.JointKernelMarkov (ParentKernelLaw earlierNonparents)

variable {n : ℕ} {D : Fin n → Type*} [∀ v, Fintype (D v)]
  [∀ v, MeasurableSpace (D v)] [∀ v, StandardBorelSpace (D v)] [∀ v, Nonempty (D v)]
  {edge : Arrow (Fin n)}

/-- A positive finite product of DAG CPTs satisfies the same ordered
regular-kernel factorization interface as the common observational model. -/
theorem parent_kernel_law (K : FiniteKernels edge D) (rank : Fin n → ℕ)
    (ranked : ∀ {u v}, edge u v → rank u < rank v) (acyclic : ∀ v, ¬ Directed edge v v)
    (positive : ∀ v row a, 0 < K.probability v row a) (base : Values D) :
    ParentKernelLaw (massOfKernels K acyclic positive base).measure (toDAG edge rank ranked)
      (fun i row => row i) := by
  classical
  let graph := toDAG edge rank ranked
  let μ := (massOfKernels K acyclic positive base).measure
  have measurable (v : Fin n) : Measurable (fun row : Values D => row v) := measurable_pi_apply v
  refine ⟨measurable, ?_⟩
  intro v
  let c := tuple (fun (i : Fin n) (row : Values D) => row i) (parentMask graph v)
  let d := tuple (fun (i : Fin n) (row : Values D) => row i) (earlierNonparents graph v)
  let combined := fun row : Values D => (c row, d row)
  let pred := Finset.univ.filter fun u => graph.rank u < graph.rank v
  have rankEdge {u w : Fin n} (h : edge u w) : graph.rank u < graph.rank w :=
    graph.edge_increases u w (toDAG_edge.mpr h)
  have ancestral : Ancestral edge (pred : Set (Fin n)) := by
    intro u w link within
    have hrank := (Finset.mem_filter.mp (show w ∈ pred from within)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (rankEdge link).trans hrank⟩
  have vOutside : v ∉ pred := fun hv => Nat.lt_irrefl _ (Finset.mem_filter.mp hv).2
  have parents (u : Fin n) (link : edge u v) : u ∈ pred :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rankEdge link⟩
  have cLocal : Local pred c := by
    intro x y agree
    funext u
    exact agree u.val (parents u.val (toDAG_edge.mp u.property))
  have dLocal : Local pred d := by
    intro x y agree
    funext u
    have member := u.property
    simp only [earlierNonparents, CI.diff, Discovery.predecessors, Bool.and_eq_true, decide_eq_true_eq] at member
    have orderPremise : graph.rank u.val < graph.rank v := member.1
    exact agree u.val (Finset.mem_filter.mpr ⟨Finset.mem_univ _, orderPremise⟩)
  have combinedLocal : Local pred combined := fun {_ _} agree => Prod.ext (cLocal agree) (dLocal agree)
  have cDetermines {x y : Values D} (same : c x = c y) : ∀ u, edge u v → x u = y u := by
    intro u link
    exact congrFun same ⟨u, toDAG_edge.mpr link⟩
  have combinedDetermines {x y : Values D} (same : combined x = combined y) : ∀ u, edge u v → x u = y u :=
    cDetermines (congrArg Prod.fst same)
  have cMeasurable : Measurable c := measurable_tuple measurable _
  have combinedMeasurable : Measurable combined := cMeasurable.prodMk (measurable_tuple measurable _)
  change condDistrib (fun row : Values D => row v) combined μ =ᵐ[μ.map combined]
    (condDistrib (fun row : Values D => row v) c μ).prodMkRight (Coords D (earlierNonparents graph v))
  apply (ae_map_iff combinedMeasurable.aemeasurable (Set.to_countable _).measurableSet).mpr
  apply Eventually.of_forall
  intro x
  rw [Kernel.prodMkRight_apply]
  apply Measure.ext_of_singleton
  intro label
  change condDistrib (fun row : Values D => row v) combined μ (combined x) {label} =
    condDistrib (fun row : Values D => row v) c μ (c x) {label}
  rw [condDistrib_cell_eq K acyclic positive base ancestral vOutside parents combined
      combinedMeasurable combinedLocal combinedDetermines x label,
    condDistrib_cell_eq K acyclic positive base ancestral vOutside parents c
      cMeasurable cLocal cDetermines x label]

end ParentKernels

end NPAdjustment.JointFiniteParentMarkov

#print axioms NPAdjustment.JointFiniteParentMarkov.measure_event_eq
#print axioms NPAdjustment.JointFiniteParentMarkov.condDistrib_cell_eq
#print axioms NPAdjustment.JointFiniteParentMarkov.parent_kernel_law
