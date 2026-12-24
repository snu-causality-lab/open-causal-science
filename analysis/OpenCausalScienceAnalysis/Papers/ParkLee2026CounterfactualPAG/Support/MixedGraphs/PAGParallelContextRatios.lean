import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPrefixMarginals
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGDistrictPartition
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SinkKernels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.Identification

/-! Parallel prefix ratios evaluated at a common treatment level agree
with the ratios of the SCM that supplies actual child-specific levels. -/

namespace CtfLean.PAGParallelContextRatios

open BowDownward LatentProjection MaximalProjectionCompletion AridInducingPaths
open NestedIntrinsicClosure PAGAncestralMarginal FiniteExogenous
open WorldTerms KernelSemantics KernelFactorization SinkKernels

variable {V : Type} {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}

/-- Change only the treatment coordinate supplied to each local response. -/
noncomputable def withTreatmentSlots (model : LocalModel Value State graph)
    (treatment : V) (level : V → Value treatment) : LocalModel Value State graph := by
  classical
  exact ⟨model.Local, model.project, fun x state parents => model.mechanism x state (fun p edge =>
    if same : treatment = p then same ▸ level x else parents p edge)⟩

private theorem matched_context_kernel (model : LocalModel Value State graph)
    (law : FiniteLaw State ℝ) (treatment : V) (level : V → Value treatment)
    (scope : V → Prop) (excluded : ¬ scope treatment)
    (row : Valuation Value) (common : Value treatment)
    (agreement : ∀ x, scope x → graph.parent treatment x → level x = common) :
    kernelMass (withTreatmentSlots model treatment level).toModel law scope row =
      kernelMass model.toModel law scope (setValue row treatment common) := by
  classical
  unfold kernelMass
  apply eventMass_eq_of_equivalence
  intro state
  rw [kernel_event_iff_parent_constraints, kernel_event_iff_parent_constraints]
  have coordinate (x : V) (inside : scope x) :
      ∀ p (edge : graph.parent p x),
        (if same : treatment = p then same ▸ level x else row p) =
          setValue row treatment common p := by
    intro p edge
    by_cases same : treatment = p
    · subst p
      simp [agreement x inside edge]
    · simp [same, setValue_other row common (Ne.symm same)]
  have equiv (x : V) (inside : scope x) :
      model.toModel.mechanism x state (fun p _ => setValue row treatment common p) =
        (withTreatmentSlots model treatment level).toModel.mechanism x state (fun p _ => row p) := by
    apply congrArg (model.mechanism x (model.project x state))
    funext p edge
    exact (coordinate x inside p edge).symm
  have output (x : V) (inside : scope x) :
      setValue row treatment common x = row x :=
    setValue_other row common (fun equal => excluded (equal ▸ inside))
  constructor
  · intro yes x inside
    rw [equiv x inside, output x inside]
    exact yes x inside
  · intro yes x inside
    rw [← equiv x inside, ← output x inside]
    exact yes x inside

/-- Union of the districts of the larger prefix that contain a new vertex. -/
def touches (diagram : Diagram V) (larger smaller : Finset V) (v : V) : Prop :=
  v ∈ larger ∧ ∃ w ∈ larger, w ∉ smaller ∧
    Ancestor (WithinSpouse diagram (· ∈ larger)) v w

private theorem touches_of_new (diagram : Diagram V) (larger smaller : Finset V) {v : V}
    (inside : v ∈ larger) (new : v ∉ smaller) : touches diagram larger smaller v :=
  ⟨inside, v, inside, new, .refl v⟩

private theorem untouched_separated (diagram : Diagram V) (larger smaller : Finset V) :
    Nonadjacent (Spouses diagram) (touches diagram larger smaller)
      (fun v => v ∈ larger ∧ ¬ touches diagram larger smaller v) := by
  constructor
  · intro v touched untouched
    exact untouched.2 touched
  · rintro p q ⟨inP, w, inW, new, path⟩ ⟨inQ, outside⟩
    have excludes (edge : Spouses diagram q p) : False :=
      outside ⟨inQ, w, inW, new, ancestor_trans (.tail (.refl _) ⟨inQ, inP, edge⟩) path⟩
    exact ⟨fun edge => excludes (edge.elim Or.inr Or.inl), excludes⟩

/-- Ordinary and child-context prefix ratios coincide. Only districts
meeting the new bucket need one common treatment level. -/
theorem contextual_prefix_ratio (diagram : Diagram V)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compatible : ∀ left right, Nonadjacent (Spouses diagram) left right →
      Independent (mass law) (model.stateBlock left) (model.stateBlock right))
    (treatment : V) (level : V → Value treatment) (row : Valuation Value)
    (larger smaller : Finset V) (sub : smaller ⊆ larger)
    (excluded : treatment ∉ larger) (common : Value treatment)
    (agrees : ∀ x, touches diagram larger smaller x → graph.parent treatment x → level x = common)
    (observedPositive : 0 < observedMass model.toModel law (setValue row treatment common))
    (contextPositive : 0 < kernelMass (withTreatmentSlots model treatment level).toModel law
      (· ∈ smaller) row) :
    kernelMass model.toModel law (· ∈ larger) (setValue row treatment common) /
      kernelMass model.toModel law (· ∈ smaller) (setValue row treatment common) =
      kernelMass (withTreatmentSlots model treatment level).toModel law (· ∈ larger) row /
        kernelMass (withTreatmentSlots model treatment level).toModel law (· ∈ smaller) row ∧
    0 < kernelMass (withTreatmentSlots model treatment level).toModel law (· ∈ larger) row := by
  classical
  let P := touches diagram larger smaller
  let R := fun v => v ∈ larger ∧ ¬ P v
  let S := fun v => v ∈ smaller ∧ P v
  have big : (· ∈ larger) = fun v => P v ∨ R v := by
    funext v
    apply propext
    exact ⟨fun h => if hP : P v then .inl hP else .inr ⟨h, hP⟩,
      fun h => h.elim (fun hP => hP.1) (fun hR => hR.1)⟩
  have little : (· ∈ smaller) = fun v => S v ∨ R v := by
    funext v
    apply propext
    exact ⟨fun h => if hP : P v then .inl ⟨h, hP⟩ else .inr ⟨sub h, hP⟩,
      fun h => h.elim (fun hS => hS.1)
        (fun hR => Classical.byContradiction (fun hm => hR.2 (touches_of_new diagram _ _ hR.1 hm)))⟩
  have sep : Nonadjacent (Spouses diagram) P R := untouched_separated diagram _ _
  have sepSmall : Nonadjacent (Spouses diagram) S R :=
    ⟨fun x h => sep.1 x h.2, fun x y h => sep.2 x y h.2⟩
  let commonRow := setValue row treatment common
  let contextual := withTreatmentSlots model treatment level
  let ord := fun part => kernelMass model.toModel law part commonRow
  let ctx := fun part => kernelMass contextual.toModel law part row
  have obig : ord (· ∈ larger) = ord P * ord R := by
    change kernelMass _ _ _ _ = _
    rw [big]
    exact kernelMass_split model law _ _ _ (compatible _ _ sep)
  have osmall : ord (· ∈ smaller) = ord S * ord R := by
    change kernelMass _ _ _ _ = _
    rw [little]
    exact kernelMass_split model law _ _ _ (compatible _ _ sepSmall)
  have cbig : ctx (· ∈ larger) = ctx P * ctx R := by
    change kernelMass _ _ _ _ = _
    rw [big]
    exact kernelMass_split contextual law _ _ _ (compatible _ _ sep)
  have csmall : ctx (· ∈ smaller) = ctx S * ctx R := by
    change kernelMass _ _ _ _ = _
    rw [little]
    exact kernelMass_split contextual law _ _ _ (compatible _ _ sepSmall)
  have equalP : ctx P = ord P :=
    matched_context_kernel model law treatment level P (fun h => excluded h.1) row common agrees
  have equalS : ctx S = ord S :=
    matched_context_kernel model law treatment level S (fun h => excluded (sub h.1))
      row common (fun x h => agrees x h.2)
  have posR : 0 < ord R := positive_kernel_of_positive_observation model.toModel law R _ observedPositive
  have posS : 0 < ord S := positive_kernel_of_positive_observation model.toModel law S _ observedPositive
  have posP : 0 < ord P := positive_kernel_of_positive_observation model.toModel law P _ observedPositive
  have contextR : 0 < ctx R := by
    change 0 < ctx (· ∈ smaller) at contextPositive
    rw [csmall, equalS] at contextPositive
    exact pos_of_mul_pos_right contextPositive posS.le
  change ord (· ∈ larger) / ord (· ∈ smaller) = ctx (· ∈ larger) / ctx (· ∈ smaller) ∧ 0 < ctx (· ∈ larger)
  rw [obig, osmall, cbig, csmall, equalP, equalS]
  constructor
  · rw [mul_comm (ord P) (ord R), mul_comm (ord S) (ord R),
      CtfLean.cancel_common_factor _ _ _ posR.ne',
      mul_comm (ord P) (ctx R), mul_comm (ord S) (ctx R),
      CtfLean.cancel_common_factor _ _ _ contextR.ne']
  · exact mul_pos posP contextR

#print axioms contextual_prefix_ratio

end CtfLean.PAGParallelContextRatios
