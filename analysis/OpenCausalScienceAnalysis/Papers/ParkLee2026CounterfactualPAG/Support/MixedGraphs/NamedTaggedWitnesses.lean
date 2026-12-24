import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedTaggedTransport
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedErrorPropagation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedNormalization

/-! The monochromatic, mixed-color, and single-table witnesses retain the
same symbolic mechanisms on every sufficiently large actual alphabet. -/

namespace CtfLean.NamedTaggedWitnesses

open WorldTerms Congruence FiniteExogenous TaggedTermModels TaggedNormalizedSupport
open TaggedErrorPropagation NamedTaggedTransport RenamedNormalization
open ComparisonCongruence (renameAtom)
open DomainExtension (mapTerm)

universe u n v
variable {Var : Type u} {Name : Var → Type n} {Value : Var → Type v} {graph : Graph Var}
variable {atoms : List (TermAtom Name graph)}

abbrev actualEvent (atoms : List (TermAtom Name graph)) (names : (x : Var) → Name x → Value x)
    (tables : ResponseState Value graph) : Prop :=
  termEventHolds (tableModel Value graph) tables (atoms.map (renameAtom names))

noncomputable def colorTables (embed : TagEmbedding atoms Value) (color : Var → Bool) :
    ResponseState Value graph :=
  responseState (realize embed (modelFor atoms color)) ()

theorem colorTables_holds_iff (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed) (color : Var → Bool) :
    actualEvent atoms names (colorTables embed color) ↔
      termEventHolds (modelFor atoms color) () (atoms.map (translateAtom atoms)) :=
  (term_event_compression (realize embed (modelFor atoms color)) () _).trans
    (actual_event_iff_tagged names embed preserves (modelFor atoms color) ())

theorem uniform_tables_accepted (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed) (color : Bool) :
    actualEvent atoms names (colorTables embed (fun _ => color)) :=
  (colorTables_holds_iff names embed preserves _).mpr (single_color_satisfies atoms color)

private theorem colorTables_recombined (embed : TagEmbedding atoms Value) (color : Var → Bool) :
    (fun x => if color x then colorTables embed (fun _ => true) x
      else colorTables embed (fun _ => false) x) = colorTables embed color := by
  funext x
  cases chosen : color x
  · simpa only [colorTables, chosen, Bool.false_eq_true, ite_false] using
      (realized_color_table_eq embed color (fun _ => false) x chosen).symm
  · simpa only [colorTables, chosen, ite_true] using
      (realized_color_table_eq embed color (fun _ => true) x chosen).symm

theorem recombination_fails (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed) (selected : ForcedValue Name graph)
    (selection : IsSelection atoms selected) (color : Var → Bool) {x v w : Var}
    (args : (p : Var) → graph.parent p x → Term Name graph p) {a : Name x}
    (forced : selected (.mechanism x args) = some a)
    (vUses : UsesMechanism v (normalizeProper selected (.mechanism x args)))
    (wUses : UsesMechanism w (normalizeProper selected (.mechanism x args)))
    (different : color v ≠ color w) :
    ¬ actualEvent atoms names (fun u => if color u then colorTables embed (fun _ => true) u
      else colorTables embed (fun _ => false) u) := by
  rw [colorTables_recombined]
  intro accepted
  exact mixed_colors_falsify_event atoms selected selection color args a forced
    (mixed_children_of_normalized_labels selected color args vUses wUses different)
    ((colorTables_holds_iff names embed preserves color).mp accepted)

theorem actual_event_of_local_witnesses (names : (x : Var) → Name x → Value x)
    (consistent : ¬ Inconsistent atoms)
    (selected : ForcedValue Name graph) (selection : IsSelection atoms selected)
    (tables : ResponseState Value graph)
    (witness : ∀ (x : Var) (args : (p : Var) → graph.parent p x → Term Name graph p) (a : Name x),
      selected (.mechanism x args) = some a →
      ∃ source : ResponseState Value graph, actualEvent atoms names source ∧
        ∀ v, UsesMechanism v (normalizeProper selected (.mechanism x args)) → tables v = source v) :
    actualEvent atoms names tables := by
  let model := tableModel Value graph
  apply (renamed_normalized_event_iff names model tables selected consistent selection).mpr
  intro x args a forced
  obtain ⟨source, accepts, agree⟩ := witness x args a forced
  have normal := (renamed_normalized_event_iff names model source selected consistent selection).mp accepts
  let term := normalizeProper selected (.mechanism x args)
  have same := eval_eq_of_mechanism_agreement model model tables source (mapTerm names term)
    (fun v used => agree v ((usesMechanism_rename_iff names v term).mp used))
  exact same.trans (normal x args a forced)

theorem actual_event_agrees_on_normalUses (names : (x : Var) → Name x → Value x)
    (consistent : ¬ Inconsistent atoms)
    (selected : ForcedValue Name graph) (selection : IsSelection atoms selected)
    {first second : ResponseState Value graph}
    (agree : ∀ v, NormalUses selected v → first v = second v) :
    actualEvent atoms names first ↔ actualEvent atoms names second := by
  constructor
  · intro accepted
    exact actual_event_of_local_witnesses names consistent selected selection second
      (fun x args a forced => ⟨first, accepted, fun v used => (agree v ⟨x, args, a, forced, used⟩).symm⟩)
  · intro accepted
    exact actual_event_of_local_witnesses names consistent selected selection first
      (fun x args a forced => ⟨second, accepted, fun v used => agree v ⟨x, args, a, forced, used⟩⟩)

theorem normalUses_iff_actual_relevant (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed) (consistent : ¬ Inconsistent atoms)
    (selected : ForcedValue Name graph) (selection : IsSelection atoms selected) (changed : Var) :
    NormalUses selected changed ↔
      ∃ accepted rejected : ResponseState Value graph,
        (∀ w, w ≠ changed → accepted w = rejected w) ∧
        actualEvent atoms names accepted ∧ ¬ actualEvent atoms names rejected := by
  classical
  constructor
  · intro occurs
    let poisoned := overrideWithError atoms (fun _ => false) changed
    let model := realize embed poisoned
    refine ⟨colorTables embed (fun _ => false), responseState model (),
      ?_, uniform_tables_accepted names embed preserves false, ?_⟩
    · intro w different
      funext inputs
      simp only [colorTables, responseState, model, poisoned, realize, overrideWithError, modelFor, ite_eq_right different]
    · intro holds
      have actual := (term_event_compression model () _).mp holds
      have normalized := (renamed_normalized_event_iff names model () selected consistent selection).mp actual
      obtain ⟨x, args, a, forced, used⟩ := occurs
      obtain ⟨rootPresent, literalPresent⟩ := derives_appears ((selection (.mechanism x args) a).mp forced)
      have computed := normalized x args a forced
      rw [actual_normalized_eq_embedded names embed preserves poisoned () selected selection
        (.mechanism x args) rootPresent] at computed
      rw [show (translate atoms (normalizeProper selected (.mechanism x args))).eval poisoned () = none from
        normalized_root_error_of_occurrence atoms selected (fun _ => false) changed args used] at computed
      exact literal_ne_error atoms literalPresent
        ((embed x).injective ((preserves x a literalPresent).trans computed.symm))
  · rintro ⟨accepted, rejected, same, holds, fails⟩
    by_contra absent
    apply fails
    apply (actual_event_agrees_on_normalUses names consistent selected selection ?_).mp holds
    intro v used
    exact same v (fun equal => absent (equal ▸ used))

#print axioms recombination_fails
#print axioms actual_event_agrees_on_normalUses
#print axioms normalUses_iff_actual_relevant

end CtfLean.NamedTaggedWitnesses
