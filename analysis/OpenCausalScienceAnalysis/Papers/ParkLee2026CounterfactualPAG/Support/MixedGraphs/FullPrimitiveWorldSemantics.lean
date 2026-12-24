import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedWorldCompilation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootFullWorlds
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalWitnessWeights
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.UniformEvidenceReduction

/-! The finite independent-root DAG presentation evaluates the original
world list and the actual supplied kernels on its named alphabet. -/

namespace CtfLean.FullPrimitiveWorldSemantics

open WorldTerms FiniteExogenous HiddenElimination
open KernelSemantics KernelFactorization TermRatioSemantics FiniteProductLaw
open CliqueRootRecording RationalWitnessWeights NamedWorldCompilation
open ComparisonCongruence UniformEvidenceReduction ObservedProjection

variable {V : Type} [Fintype V] [DecidableEq V]
variable {Value Name : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable {model : PositiveModel Value graph bidirected} {n : Nat}

noncomputable def fullKernel (roots : Presentation model) (retained : V → Prop)
    (row : Valuation Value) : ℝ := by
  classical
  exact mass roots.paddedLaw (fun state => ∀ x, retained x →
    runHard roots.fullModel state (roots.fullHard (clampOutside retained row)) (.inl x) = row x)

noncomputable def fullObservation (roots : Presentation model) (row : Valuation Value) : ℝ :=
  mass roots.paddedLaw (fun state => ∀ x,
    runHard roots.fullModel state (roots.fullHard (fun _ => none)) (.inl x) = row x)

theorem fullKernel_eq (roots : Presentation model) (retained : V → Prop) (row : Valuation Value) :
    fullKernel roots retained row = kernelMass model.mechanism.toModel model.law retained row := by
  rw [← roots.padded_kernel_eq]
  unfold fullKernel kernelMass
  change mass roots.paddedLaw _ = mass roots.paddedLaw _
  congr 1
  funext state
  exact propext (by simp only [roots.full_hard_observed])

theorem fullObservation_eq (roots : Presentation model) (row : Valuation Value) :
    fullObservation roots row = observedMass model.mechanism.toModel model.law row := by
  rw [← roots.padded_observed_eq]
  unfold fullObservation observedMass
  change mass roots.paddedLaw _ = mass roots.paddedLaw _
  congr 1
  funext state
  exact propext (by simp only [roots.full_hard_observed])

theorem fullObservation_positive (roots : Presentation model) (row : Valuation Value) :
    0 < fullObservation roots row :=
  (fullObservation_eq roots row).symm ▸ model.positive row

/-- Scoped primitive roots have a genuine product distribution on the
state space of the promoted full model. -/
theorem fullPrimitiveRootBlocks_independent (roots : Presentation model)
    (left right : roots.Root ⊕ Presentation.EdgeRoot bidirected → Prop)
    (disjoint : ∀ r, left r → ¬ right r) :
    Independent (mass roots.paddedLaw) (restrictBlock left) (restrictBlock right) := by
  let _ := roots.paddedRootFinite
  let _ := roots.paddedRootDecidableEq
  let _ := roots.paddedValueFinite
  unfold Presentation.paddedLaw
  rw [ofProduct_mass]
  exact product_independent_blocks _ roots.paddedWeight_normalized left right disjoint

omit [Fintype V] [DecidableEq V] in
theorem fullPrimitiveWeights_rational (roots : Presentation model)
    (rational : ∀ r a, IsRational (roots.weight r a)) :
    ∀ r a, IsRational (roots.paddedWeight r a) := by
  rintro (r | edge) a
  · exact rational r a
  · exact isRational_one

theorem fullPrimitiveRows_rational (roots : Presentation model)
    (rational : ∀ r a, IsRational (roots.weight r a)) :
    RationalRows roots.paddedLaw := by
  let _ := roots.paddedRootFinite
  let _ := roots.paddedRootDecidableEq
  let _ := roots.paddedValueFinite
  exact productLaw_rationalRows _ (fullPrimitiveWeights_rational roots rational)
    roots.paddedWeight_nonnegative roots.paddedWeight_normalized

/-- Exact ordinary directed and bidirected projection on the observed labels. -/
def ExactOrdinaryProjection (roots : Presentation model) : Prop :=
  ∀ x y : V,
    let p := ordinaryProjection roots.paddedSCM (fun _ => True)
    let a : Observed (fun (_ : V) => True) := ⟨x, trivial⟩
    let b : Observed (fun (_ : V) => True) := ⟨y, trivial⟩
    (p.directed a b ↔ graph.parent x y) ∧ (p.bidirected a b ↔ bidirected x y)

omit [Fintype V] [DecidableEq V] in
theorem exactOrdinaryProjection (roots : Presentation model)
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (loopless : ∀ x, ¬ bidirected x x) :
    ExactOrdinaryProjection roots :=
  roots.padded_projection symmetric loopless

noncomputable def fullNamedWorldMass (roots : Presentation model) (names : ∀ x, Name x → Value x)
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n)) : ℝ :=
  mass roots.paddedLaw (fun state =>
    worldEventHolds
      (runWorld (runHard roots.fullModel state) (roots.fullPlan (renamePlan names plan)))
      ((atoms.map (renameWorldAtom names)).map roots.fullAtom))

theorem fullNamedWorldMass_eq (roots : Presentation model) (names : ∀ x, Name x → Value x)
    (plan : WorldPlan Name n) (atoms : List (WorldAtom Name n)) :
    fullNamedWorldMass roots names plan atoms =
      termProbability model ((atoms.map (compileAtom graph plan)).map (renameAtom names)) := by
  unfold fullNamedWorldMass
  rw [roots.full_world_event_probability_eq]
  have events (state : model.State) :=
    compiled_event_iff model.mechanism.toModel state (renamePlan names plan) (atoms.map (renameWorldAtom names))
  simp only [compile_renameWorldEvent] at events
  change mass model.law _ = mass model.law _
  congr 1
  exact funext fun state => propext (events state).symm

noncomputable def observationMenu (_ : Unit) : List V := (Finset.univ : Finset V).toList

omit [Fintype V] [DecidableEq V] in
private theorem observed_eq_kernelFull (row : Valuation Value) :
    observedMass model.mechanism.toModel model.law row =
      kernelMass model.mechanism.toModel model.law (fun _ => True) row := by
  classical
  unfold observedMass kernelMass
  apply @eventMass_eq_of_equivalence
  intro state
  have clamp (decideFull : DecidablePred (fun _ : V => True)) :
      @clampOutside V Value (fun _ => True) decideFull row = fun _ => none := by
    funext x
    exact ite_eq_left trivial
  rw [clamp]
  exact ⟨fun h x _ => h x, fun h x => h x trivial⟩

theorem observational_supplied_eq (roots : Presentation model) (row : Valuation Value) :
    RealWeights.supplied (observationMenu : Unit → List V) model () row = fullObservation roots row := by
  unfold RealWeights.supplied
  have all : (fun x : V => x ∈ observationMenu ()) = fun _ => True := by
    funext x
    apply propext
    simp [observationMenu]
  rw [all, ← observed_eq_kernelFull, fullObservation_eq]

#print axioms fullNamedWorldMass_eq
#print axioms fullPrimitiveRootBlocks_independent
#print axioms observational_supplied_eq

end CtfLean.FullPrimitiveWorldSemantics
