import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RelabelProductLaw
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RealWeights

/-! Extend positive graph-compatible real-weight SCMs along finite domain retractions. -/

namespace CtfLean.CompatibleRelabeling

open WorldTerms KernelSemantics KernelFactorization FiniteExogenous
open DomainExtension RelabelTableLaw RelabelProductLaw

universe u v w s l
variable {Var : Type u} {Old : Var → Type v} {New : Var → Type w}
variable {State : Type s} {graph : Graph Var} {bidirected : Var → Var → Prop}

/-- The new local state of a vertex records only its own original local
state and its own relabeling table. -/
def decorateLocalModel (extension : Extension Old New)
    (original : LocalModel.{u, v, s, l} Old State graph) :
    LocalModel.{u, w, max s u v w, max l v w} New (State × Selection extension) graph where
  Local x := original.Local x × (Old x → New x)
  project x sample := (original.project x sample.1, sample.2.pick x)
  mechanism x localState parents :=
    localState.2 (original.mechanism x localState.1
      (fun p edge => extension.project p (parents p edge)))

@[simp] theorem decorateLocalModel_toModel (extension : Extension Old New)
    (original : LocalModel.{u, v, s, l} Old State graph) :
    (decorateLocalModel extension original).toModel = decorateModel extension original.toModel :=
  rfl

section Compatibility

variable [Fintype Var] [∀ x, Fintype (Old x)] [∀ x, Fintype (New x)]

/-- The enlarged SCM is compatible with the original causal diagram. -/
theorem uniform_compatible (extension : Extension Old New)
    (original : LocalModel.{u, v, s, l} Old State graph) (law : FiniteLaw State ℝ)
    (compatible : TermDAGEvaluation.Compatible original law bidirected) :
    TermDAGEvaluation.Compatible (decorateLocalModel extension original)
      (product law (uniformLaw extension)) bidirected := by
  classical
  intro left right separated
  have joint := independent_pairs law (uniformLaw extension)
    (original.stateBlock left) (original.stateBlock right)
    (blockTable extension left) (blockTable extension right)
    (compatible left right separated) (uniformLaw_independent extension left right separated.1)
  let gather (block : Var → Prop) (old :
      ((x : Subtype block) → original.Local x.val) ×
      ((cell : {c : TableCell Old // block c.1}) → Fiber extension cell.val)) :
      (x : Subtype block) → (decorateLocalModel extension original).Local x.val :=
    fun x => (old.1 x, fun a => (old.2 ⟨⟨x.val, a⟩, x.property⟩).val)
  exact joint.map (gather left) (gather right)

end Compatibility

private theorem mass_congr {A : Type*} (law : FiniteLaw A ℝ)
    (p q : A → Prop) (same : ∀ a, p a ↔ q a) : mass law p = mass law q := by
  rw [show p = q from funext fun a => propext (same a)]

private theorem positive_of_point {A : Type*} (law : FiniteLaw A ℝ) (event : A → Prop)
    (point : A) (h : event point) (positive : 0 < mass law (fun a => a = point)) :
    0 < mass law event := by
  classical
  exact lt_of_lt_of_le positive (eventMass_le_of_implication law _ _ (fun _ eq => eq ▸ h))

noncomputable def nameFactor (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension) ℝ) (atoms : List (TermAtom Old graph)) : ℝ :=
  mass tables (fun table => ∀ pair, Required atoms pair → KeepsName extension table pair)

noncomputable def kernelFactor (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension) ℝ) (retained : Var → Prop)
    (row : Valuation New) : ℝ :=
  mass tables (fun table => ∀ x, retained x → table.pick x (extension.project x (row x)) = row x)

noncomputable def eventProbability (model : Model Old State graph) (law : FiniteLaw State ℝ)
    (atoms : List (TermAtom Old graph)) : ℝ :=
  mass law (fun state => termEventHolds model state atoms)

noncomputable def conditionalProbability (model : Model Old State graph) (law : FiniteLaw State ℝ)
    (outcome evidence : List (TermAtom Old graph)) : ℝ :=
  eventProbability model law (outcome ++ evidence) / eventProbability model law evidence

theorem event_scale (extension : Extension Old New) (model : Model Old State graph)
    (law : FiniteLaw State ℝ) (tables : FiniteLaw (Selection extension) ℝ)
    (atoms : List (TermAtom Old graph)) :
    eventProbability (decorateModel extension model) (product law tables)
        (atoms.map (includeAtom extension)) =
      eventProbability model law atoms * nameFactor extension tables atoms := by
  unfold eventProbability nameFactor
  rw [← mass_rectangle]
  apply mass_congr
  rintro ⟨state, choice⟩
  exact included_event_iff extension model state choice atoms

theorem kernel_scale (extension : Extension Old New) (model : Model Old State graph)
    (law : FiniteLaw State ℝ) (tables : FiniteLaw (Selection extension) ℝ)
    (retained : Var → Prop) (row : Valuation New) :
    kernelMass (decorateModel extension model) (product law tables) retained row =
      kernelMass model law retained (fun x => extension.project x (row x)) *
        kernelFactor extension tables retained row := by
  classical
  change mass (product law tables)
      (fun sample => ∀ x, retained x →
        runHard (decorateModel extension model) sample (clampOutside retained row) x = row x) =
    mass law (fun state => ∀ x, retained x →
      runHard model state (clampOutside retained (fun y => extension.project y (row y))) x =
        extension.project x (row x)) * _
  unfold kernelFactor
  rw [← mass_rectangle]
  apply mass_congr
  rintro ⟨state, choice⟩
  exact kernel_event_iff extension model state choice retained row

theorem conditional_scale (extension : Extension Old New) (model : Model Old State graph)
    (law : FiniteLaw State ℝ) (tables : FiniteLaw (Selection extension) ℝ)
    (outcome evidence : List (TermAtom Old graph)) :
    conditionalProbability (decorateModel extension model) (product law tables)
        (outcome.map (includeAtom extension)) (evidence.map (includeAtom extension)) =
      conditionalProbability model law outcome evidence *
        (nameFactor extension tables (outcome ++ evidence) / nameFactor extension tables evidence) := by
  unfold conditionalProbability
  rw [← List.map_append, event_scale, event_scale, mul_div_mul_comm]

private theorem observed_eq_kernel (model : Model Old State graph) (law : FiniteLaw State ℝ)
    (row : Valuation Old) : observedMass model law row = kernelMass model law (fun _ => True) row := by
  classical
  unfold observedMass kernelMass
  apply @eventMass_eq_of_equivalence
  intro state
  have clamp (decideFull : DecidablePred (fun _ : Var => True)) :
      @clampOutside Var Old (fun _ => True) decideFull row = fun _ => none := by
    funext x
    exact ite_eq_left trivial
  rw [clamp]
  exact ⟨fun h x _ => h x, fun h x => h x trivial⟩


section Uniform

variable [Fintype Var] [∀ x, Fintype (Old x)] [∀ x, Fintype (New x)]

theorem nameFactor_positive (extension : Extension Old New) (atoms : List (TermAtom Old graph)) :
    0 < nameFactor extension (uniformLaw extension) atoms :=
  positive_of_point _ _ (namedSelection extension) (fun _ _ => rfl)
    (uniformLaw_fullSupport extension _)

theorem kernelFactor_positive (extension : Extension Old New) (retained : Var → Prop)
    (row : Valuation New) : 0 < kernelFactor extension (uniformLaw extension) retained row := by
  apply positive_of_point _ _ (rowSelection extension row) _ (uniformLaw_fullSupport extension _)
  intro x _
  simp [rowSelection]


theorem observation_positive (extension : Extension Old New) (model : Model Old State graph)
    (law : FiniteLaw State ℝ) (positive : ∀ row, 0 < observedMass model law row)
    (row : Valuation New) :
    0 < observedMass (decorateModel extension model) (product law (uniformLaw extension)) row := by
  rw [observed_eq_kernel, kernel_scale, ← observed_eq_kernel]
  exact mul_pos (positive _) (kernelFactor_positive extension _ _)

end Uniform

section Countermodels

variable {V : Type} {Small : V → Type v} {Large : V → Type w}
variable {g : Graph V} {adj : V → V → Prop} {Experiment : Type}
variable [Fintype V] [∀ x, Fintype (Small x)] [∀ x, Fintype (Large x)]

noncomputable def extendPositiveModel (extension : Extension Small Large)
    (model : RealWeights.PositiveModel.{v, s} Small g adj) :
    RealWeights.PositiveModel.{w, max s v w} Large g adj where
  State := model.State × Selection extension
  mechanism := decorateLocalModel extension model.mechanism
  law := product model.law (uniformLaw extension)
  independent := uniform_compatible extension model.mechanism model.law model.independent
  positive := observation_positive extension model.mechanism.toModel model.law model.positive

theorem supplied_agreement (extension : Extension Small Large) (experiments : Experiment → List V)
    (left right : RealWeights.PositiveModel.{v, s} Small g adj)
    (agreement : RealWeights.supplied experiments left = RealWeights.supplied experiments right) :
    RealWeights.supplied experiments (extendPositiveModel extension left) =
      RealWeights.supplied experiments (extendPositiveModel extension right) := by
  funext experiment row
  have same := congrFun (congrFun agreement experiment) (fun x => extension.project x (row x))
  unfold RealWeights.supplied at same ⊢
  change kernelMass (decorateModel extension left.mechanism.toModel)
      (product left.law (uniformLaw extension)) (fun x => x ∈ experiments experiment) row =
    kernelMass (decorateModel extension right.mechanism.toModel)
      (product right.law (uniformLaw extension)) (fun x => x ∈ experiments experiment) row
  rw [kernel_scale, kernel_scale, same]

theorem unconditional_persistence (extension : Extension Small Large)
    (experiments : Experiment → List V) (left right : RealWeights.PositiveModel.{v, s} Small g adj)
    (atoms : List (TermAtom Small g))
    (agreement : RealWeights.supplied experiments left = RealWeights.supplied experiments right)
    (different : eventProbability left.mechanism.toModel left.law atoms ≠
      eventProbability right.mechanism.toModel right.law atoms) :
    ∃ left' right' : RealWeights.PositiveModel.{w, max s v w} Large g adj,
      RealWeights.supplied experiments left' = RealWeights.supplied experiments right' ∧
      eventProbability left'.mechanism.toModel left'.law (atoms.map (includeAtom extension)) ≠
      eventProbability right'.mechanism.toModel right'.law (atoms.map (includeAtom extension)) := by
  refine ⟨extendPositiveModel extension left, extendPositiveModel extension right,
    supplied_agreement extension experiments left right agreement, ?_⟩
  change eventProbability (decorateModel extension left.mechanism.toModel)
      (product left.law (uniformLaw extension)) (atoms.map (includeAtom extension)) ≠
    eventProbability (decorateModel extension right.mechanism.toModel)
      (product right.law (uniformLaw extension)) (atoms.map (includeAtom extension))
  rw [event_scale, event_scale]
  exact fun same => different (mul_right_cancel₀ (nameFactor_positive extension atoms).ne' same)

theorem conditional_persistence (extension : Extension Small Large)
    (experiments : Experiment → List V) (left right : RealWeights.PositiveModel.{v, s} Small g adj)
    (outcome evidence : List (TermAtom Small g))
    (agreement : RealWeights.supplied experiments left = RealWeights.supplied experiments right)
    (leftDefined : 0 < eventProbability left.mechanism.toModel left.law evidence)
    (rightDefined : 0 < eventProbability right.mechanism.toModel right.law evidence)
    (different : conditionalProbability left.mechanism.toModel left.law outcome evidence ≠
      conditionalProbability right.mechanism.toModel right.law outcome evidence) :
    ∃ left' right' : RealWeights.PositiveModel.{w, max s v w} Large g adj,
      RealWeights.supplied experiments left' = RealWeights.supplied experiments right' ∧
      0 < eventProbability left'.mechanism.toModel left'.law (evidence.map (includeAtom extension)) ∧
      0 < eventProbability right'.mechanism.toModel right'.law (evidence.map (includeAtom extension)) ∧
      conditionalProbability left'.mechanism.toModel left'.law
        (outcome.map (includeAtom extension)) (evidence.map (includeAtom extension)) ≠
      conditionalProbability right'.mechanism.toModel right'.law
        (outcome.map (includeAtom extension)) (evidence.map (includeAtom extension)) := by
  have factor := nameFactor_positive extension evidence
  refine ⟨extendPositiveModel extension left, extendPositiveModel extension right,
    supplied_agreement extension experiments left right agreement, ?_, ?_, ?_⟩
  · change 0 < eventProbability (decorateModel extension left.mechanism.toModel)
      (product left.law (uniformLaw extension)) (evidence.map (includeAtom extension))
    rw [event_scale]
    exact mul_pos leftDefined factor
  · change 0 < eventProbability (decorateModel extension right.mechanism.toModel)
      (product right.law (uniformLaw extension)) (evidence.map (includeAtom extension))
    rw [event_scale]
    exact mul_pos rightDefined factor
  · change conditionalProbability (decorateModel extension left.mechanism.toModel)
        (product left.law (uniformLaw extension)) (outcome.map (includeAtom extension))
          (evidence.map (includeAtom extension)) ≠
      conditionalProbability (decorateModel extension right.mechanism.toModel)
        (product right.law (uniformLaw extension)) (outcome.map (includeAtom extension))
          (evidence.map (includeAtom extension))
    rw [conditional_scale, conditional_scale]
    exact fun same => different
      (mul_right_cancel₀ (div_pos (nameFactor_positive extension (outcome ++ evidence)) factor).ne' same)

end Countermodels

#print axioms uniform_compatible
#print axioms unconditional_persistence
#print axioms conditional_persistence

end CtfLean.CompatibleRelabeling
