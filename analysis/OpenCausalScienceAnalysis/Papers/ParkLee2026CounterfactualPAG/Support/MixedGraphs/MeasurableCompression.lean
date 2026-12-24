import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Probability.Independence.Basic
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.WeightedCompression

/-! Measurable exogenous laws compress to finite real-weight laws. The finite
response carrier is discrete; no discreteness is required of the exogenous space. -/

namespace CtfLean.MeasurableCompression

open MeasureTheory ProbabilityTheory
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization

universe u v w l a b t
variable {Exo : Type w} [MeasurableSpace Exo]
variable {Table : Type t} [MeasurableSpace Table] [DiscreteMeasurableSpace Table]

noncomputable def realMass (μ : Measure Exo) : EventMass Exo ℝ :=
  fun event => μ.real {s | event s}

/-- Use the pullback under a measurable table map to give all table events
their real-valued probabilities. Additivity is only used on measurable sets of Exo. -/
noncomputable def tableProbability (μ : Measure Exo) [IsProbabilityMeasure μ]
    (table : Exo → Table) (hTable : Measurable table) : FinitelyAdditiveProbability Table ℝ where
  mass := pushforward (realMass μ) table
  empty := by
    change μ.real (∅ : Set Exo) = 0
    exact measureReal_empty
  total := by
    change μ.real (Set.univ : Set Exo) = 1
    simp [Measure.real]
  nonnegative _ := measureReal_nonneg
  add_union left right separate := by
    change μ.real ((table ⁻¹' {t | left t}) ∪ (table ⁻¹' {t | right t})) =
      μ.real (table ⁻¹' {t | left t}) + μ.real (table ⁻¹' {t | right t})
    have hDisjoint : Disjoint (table ⁻¹' {t | left t}) (table ⁻¹' {t | right t}) :=
      Set.disjoint_left.mpr (fun s hLeft hRight => separate (table s) ⟨hLeft, hRight⟩)
    exact measureReal_union hDisjoint (hTable (MeasurableSet.of_discrete (s := {t | right t})))

/-- A finite weighted table law containing one atom per distinct table. -/
noncomputable def ofMeasurableImage (μ : Measure Exo) [IsProbabilityMeasure μ]
    (table : Exo → Table) (hTable : Measurable table) (entries : List Table)
    (distinct : entries.Nodup) (all : ∀ value, value ∈ entries) : FiniteLaw Table ℝ :=
  WeightedCompression.ofProbability (tableProbability μ table hTable) entries distinct all

theorem ofMeasurableImage_mass (μ : Measure Exo) [IsProbabilityMeasure μ]
    (table : Exo → Table) (hTable : Measurable table) (entries : List Table)
    (distinct : entries.Nodup) (all : ∀ value, value ∈ entries) :
    mass (ofMeasurableImage μ table hTable entries distinct all) =
      pushforward (realMass μ) table :=
  WeightedCompression.ofProbability_mass (tableProbability μ table hTable) entries distinct all

theorem ofMeasurableImage_event (μ : Measure Exo) [IsProbabilityMeasure μ]
    (table : Exo → Table) (hTable : Measurable table) (entries : List Table)
    (distinct : entries.Nodup) (all : ∀ value, value ∈ entries) (event : Table → Prop) :
    mass (ofMeasurableImage μ table hTable entries distinct all) event =
      μ.real (table ⁻¹' {value | event value}) := by
  rw [ofMeasurableImage_mass]
  rfl

variable {Left : Type a} [MeasurableSpace Left] [DiscreteMeasurableSpace Left]
variable {Right : Type b} [MeasurableSpace Right] [DiscreteMeasurableSpace Right]

/-- For maps into discrete spaces, Mathlib's probabilistic independence is
the real event-mass independence used in the finite causal-law modules. -/
theorem realMass_independent (μ : Measure Exo) {left : Exo → Left} {right : Exo → Right}
    (independent : IndepFun left right μ) : Independent (realMass μ) left right := by
  intro eLeft eRight
  have h := (indepFun_iff_measure_inter_preimage_eq_mul.mp independent)
    {x | eLeft x} {y | eRight y} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have hReal := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_mul] at hReal
  exact hReal

theorem ofMeasurableImage_independent (μ : Measure Exo) [IsProbabilityMeasure μ]
    (table : Exo → Table) (hTable : Measurable table) (entries : List Table)
    (distinct : entries.Nodup) (all : ∀ value, value ∈ entries)
    (left : Table → Left) (right : Table → Right)
    (independent : IndepFun (left ∘ table) (right ∘ table) μ) :
    Independent (mass (ofMeasurableImage μ table hTable entries distinct all)) left right := by
  rw [ofMeasurableImage_mass]
  exact realMass_independent μ independent

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}

abbrev ResponseBlock (Value : Var → Type v) (graph : Graph Var) (block : Var → Prop) :=
  (x : Subtype block) → ResponseTable Value graph x.val

abbrev LocalBlock (model : LocalModel Value Exo graph) (block : Var → Prop) :=
  (x : Subtype block) → model.Local x.val

def blockTables (model : LocalModel Value Exo graph) (block : Var → Prop)
    (localValues : LocalBlock model block) : ResponseBlock Value graph block :=
  fun x => model.mechanism x.val (localValues x)

theorem measurable_responseState (model : LocalModel Value Exo graph)
    [∀ x, MeasurableSpace (model.Local x)] [∀ x, MeasurableSpace (ResponseTable Value graph x)]
    (hProject : ∀ x, Measurable (model.project x))
    (hMechanism : ∀ x, Measurable (model.mechanism x)) :
    Measurable (responseState model.toModel) := by
  apply measurable_pi_iff.mpr
  intro x
  exact (hMechanism x).comp (hProject x)

omit [MeasurableSpace Exo] in
theorem measurable_blockTables (model : LocalModel Value Exo graph)
    [∀ x, MeasurableSpace (model.Local x)] [∀ x, MeasurableSpace (ResponseTable Value graph x)]
    (hMechanism : ∀ x, Measurable (model.mechanism x)) (block : Var → Prop) :
    Measurable (blockTables model block) := by
  apply measurable_pi_iff.mpr
  intro x
  exact (hMechanism x.val).comp (measurable_pi_apply x)

theorem indepFun_responseBlocks (μ : Measure Exo) (model : LocalModel Value Exo graph)
    (left right : Var → Prop)
    [MeasurableSpace (LocalBlock model left)] [MeasurableSpace (LocalBlock model right)]
    [MeasurableSpace (ResponseBlock Value graph left)] [MeasurableSpace (ResponseBlock Value graph right)]
    (independent : IndepFun (model.stateBlock left) (model.stateBlock right) μ)
    (hLeft : Measurable (blockTables model left)) (hRight : Measurable (blockTables model right)) :
    IndepFun (restrictBlock left ∘ responseState model.toModel)
      (restrictBlock right ∘ responseState model.toModel) μ :=
  independent.comp hLeft hRight

theorem exists_measurable_weighted_response_law (μ : Measure Exo) [IsProbabilityMeasure μ]
    (model : Model Value Exo graph)
    [MeasurableSpace (ResponseState Value graph)] [DiscreteMeasurableSpace (ResponseState Value graph)]
    (hTable : Measurable (responseState model))
    (varEnumeration : Enumerated Var) (domains : ∀ x, Enumerated (Value x))
    (default : Valuation Value) :
    ∃ weighted : FiniteLaw (ResponseState Value graph) ℝ,
      mass weighted = pushforward (realMass μ) (responseState model) := by
  obtain ⟨values, allValues⟩ := response_state_finite (graph := graph) varEnumeration domains default
  obtain ⟨entries, distinct, members⟩ := FiniteLists.nodup_with_same_members values
  have all := fun value => (members value).mpr (allValues value)
  exact ⟨ofMeasurableImage μ (responseState model) hTable entries distinct all,
    ofMeasurableImage_mass μ (responseState model) hTable entries distinct all⟩

/-- The same finite law works for all nonadjacent pairs. The premises
refer to independence of the original local exogenous blocks and to
measurability of their deterministic response-table maps. -/
theorem exists_measurable_compatible_response_law
    (μ : Measure Exo) [IsProbabilityMeasure μ] (model : LocalModel Value Exo graph)
    [MeasurableSpace (ResponseState Value graph)] [DiscreteMeasurableSpace (ResponseState Value graph)]
    [∀ block, MeasurableSpace (LocalBlock model block)]
    [∀ block, MeasurableSpace (ResponseBlock Value graph block)]
    [∀ block, DiscreteMeasurableSpace (ResponseBlock Value graph block)]
    (hTable : Measurable (responseState model.toModel))
    (varEnumeration : Enumerated Var) (domains : ∀ x, Enumerated (Value x))
    (default : Valuation Value) (bidirected : Var → Var → Prop)
    (hBlocks : ∀ block, Measurable (blockTables model block))
    (compatible : ∀ left right, Nonadjacent bidirected left right →
      IndepFun (model.stateBlock left) (model.stateBlock right) μ) :
    ∃ weighted : FiniteLaw (ResponseState Value graph) ℝ,
      mass weighted = pushforward (realMass μ) (responseState model.toModel) ∧
      ∀ left right, Nonadjacent bidirected left right →
        Independent (mass weighted) (restrictBlock left) (restrictBlock right) := by
  obtain ⟨weighted, hMass⟩ := exists_measurable_weighted_response_law μ model.toModel hTable
    varEnumeration domains default
  refine ⟨weighted, hMass, ?_⟩
  intro left right separate
  rw [hMass]
  exact realMass_independent μ
    (indepFun_responseBlocks μ model left right (compatible left right separate)
      (hBlocks left) (hBlocks right))

#print axioms ofMeasurableImage_mass
#print axioms ofMeasurableImage_independent
#print axioms measurable_blockTables
#print axioms exists_measurable_compatible_response_law

end CtfLean.MeasurableCompression
