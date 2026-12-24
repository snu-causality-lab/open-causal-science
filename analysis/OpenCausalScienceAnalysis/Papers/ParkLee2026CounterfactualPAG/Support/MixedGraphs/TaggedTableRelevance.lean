import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedTableRecombination
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedErrorPropagation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedNormalizedTransport
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedTableLocality

/-! On an alphabet meeting the tag count, changing one mechanism's
response table can detect precisely the symbols in the normalized event. -/

namespace CtfLean.TaggedTableRelevance

open WorldTerms Congruence TaggedTermModels FiniteExogenous
open TaggedNormalizedSupport TaggedModelTransport TaggedAlphabet TaggedTableRecombination
open TaggedErrorPropagation NormalizedTableLocality

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable {atoms : List (TermAtom Value graph)}

theorem occurrence_has_single_table_witness (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (preservesNames : ∀ x a, Appears atoms (.constant x a) →
      embedding x (literal atoms x a) = a)
    (consistent : ¬ Inconsistent atoms) (selected : ForcedValue Value graph)
    (selection : IsSelection atoms selected) {changed : Var}
    (occurs : NormalUses selected changed) :
    ∃ accepted rejected : ResponseState Value graph,
      (∀ w, w ≠ changed → accepted w = rejected w) ∧
      termEventHolds (tableModel Value graph) accepted atoms ∧
      ¬ termEventHolds (tableModel Value graph) rejected atoms := by
  classical
  let poisoned := overrideWithError atoms (fun _ => false) changed
  let model := realizeModel embedding poisoned
  refine ⟨colorTables embedding (fun _ => false), responseState model (), ?_, ?_, ?_⟩
  · intro w different
    funext inputs
    simp only [colorTables, responseState, model, poisoned, realizeModel,
      overrideWithError, modelFor, ite_eq_right different]
  · exact (colorTables_holds_iff embedding preservesNames _).mpr (single_color_satisfies atoms false)
  · intro holds
    have actual := (term_event_compression model () atoms).mp holds
    have normalized := (normalized_event_iff model () consistent selected selection).mp actual
    obtain ⟨x, args, a, forced, used⟩ := occurs
    have derived := (selection (.mechanism x args) a).mp forced
    obtain ⟨rootPresent, namePresent⟩ := derives_appears derived
    have computed := normalized x args a forced
    rw [eval_translate_normalizeProper_realize embedding preservesNames poisoned () selected selection
      (.mechanism x args) rootPresent] at computed
    rw [show (translate atoms (normalizeProper selected (.mechanism x args))).eval poisoned () = none from
      normalized_root_error_of_occurrence atoms selected (fun _ => false) changed args used] at computed
    exact literal_ne_error atoms namePresent
      ((embedding x).injective ((preservesNames x a namePresent).trans computed.symm))

variable [Fintype Var] [∀ x, Fintype (Value x)]

/-- A response-function variable is relevant exactly when its function
symbol occurs in at least one retained normalized equation. -/
theorem occurrence_iff_table_relevant (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x))
    (changed : Var) :
    NormalUses (chooseForcedValue atoms) changed ↔
      ∃ accepted rejected : ResponseState Value graph,
        (∀ w, w ≠ changed → accepted w = rejected w) ∧
        termEventHolds (tableModel Value graph) accepted atoms ∧
        ¬ termEventHolds (tableModel Value graph) rejected atoms := by
  let selected : ForcedValue Value graph := chooseForcedValue atoms
  have selection : IsSelection atoms selected := chooseForcedValue_correct consistent
  constructor
  · intro occurs
    obtain ⟨embedding, preservesNames⟩ := exists_actualAlphabetEmbeddings atoms consistent room
    exact occurrence_has_single_table_witness embedding preservesNames consistent selected selection occurs
  · rintro ⟨accepted, rejected, same, holds, fails⟩
    by_contra absent
    apply fails
    apply (event_eq_of_agreement_on_normal_uses consistent selected selection ?_).mp holds
    intro w used
    exact same w (fun equal => absent (equal ▸ used))

#print axioms occurrence_has_single_table_witness
#print axioms occurrence_iff_table_relevant

end CtfLean.TaggedTableRelevance
