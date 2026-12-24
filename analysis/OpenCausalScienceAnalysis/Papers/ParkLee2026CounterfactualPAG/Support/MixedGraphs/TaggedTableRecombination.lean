import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedAlphabetEmbedding
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedNormalizedSupport
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedModelTransport

/-! Different colors on one normalized equation obstruct Cartesian
recombination on the original finite alphabets. -/

namespace CtfLean.TaggedTableRecombination

open WorldTerms Congruence TaggedTermModels FiniteExogenous
open TaggedNormalizedSupport TaggedModelTransport TaggedAlphabet

universe u v
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var}
variable {atoms : List (TermAtom Value graph)}

/-- The actual complete response tables, with each vertex choosing the
specified color and allocated tagged values in its own alphabet. -/
noncomputable def colorTables (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (labeling : Var → Bool) : ResponseState Value graph :=
  responseState (realizeModel embedding (modelFor atoms labeling)) ()

theorem colorTables_holds_iff (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (preservesNames : ∀ x a, Appears atoms (.constant x a) →
      embedding x (literal atoms x a) = a)
    (labeling : Var → Bool) :
    termEventHolds (tableModel Value graph) (colorTables embedding labeling) atoms ↔
      termEventHolds (modelFor atoms labeling) () (atoms.map (translateAtom atoms)) :=
  (term_event_compression (realizeModel embedding (modelFor atoms labeling)) () atoms).trans
    (termEventHolds_realize_iff embedding preservesNames (modelFor atoms labeling) ())

theorem colorTables_recombined (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (labeling : Var → Bool) :
    (fun x => if labeling x then colorTables embedding (fun _ => true) x
      else colorTables embedding (fun _ => false) x) = colorTables embedding labeling := by
  funext x
  cases chosen : labeling x
  · simpa only [colorTables, chosen, Bool.false_eq_true, ite_false] using
      (realizeModelFor_response_eq_of_color embedding labeling (fun _ => false) x chosen).symm
  · simpa only [colorTables, chosen, ite_true] using
      (realizeModelFor_response_eq_of_color embedding labeling (fun _ => true) x chosen).symm

/-- If a retained normalized equation uses mechanisms given different
colors, the two monochromatic tuples satisfy the original event while
their specified recombination fails it. -/
theorem recombination_falsifies (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (preservesNames : ∀ x a, Appears atoms (.constant x a) →
      embedding x (literal atoms x a) = a)
    (selected : ForcedValue Value graph) (selection : IsSelection atoms selected)
    (labeling : Var → Bool) {x v w : Var}
    (args : (p : Var) → graph.parent p x → Term Value graph p)
    {a : Value x} (forced : selected (.mechanism x args) = some a)
    (vOccurs : UsesMechanism v (normalizeProper selected (.mechanism x args)))
    (wOccurs : UsesMechanism w (normalizeProper selected (.mechanism x args)))
    (different : labeling v ≠ labeling w) :
    ∃ first second : ResponseState Value graph,
      termEventHolds (tableModel Value graph) first atoms ∧
      termEventHolds (tableModel Value graph) second atoms ∧
      ¬ termEventHolds (tableModel Value graph)
        (fun x => if labeling x then second x else first x) atoms := by
  refine ⟨colorTables embedding (fun _ => false), colorTables embedding (fun _ => true),
    (colorTables_holds_iff embedding preservesNames _).mpr (single_color_satisfies atoms false),
    (colorTables_holds_iff embedding preservesNames _).mpr (single_color_satisfies atoms true), ?_⟩
  rw [colorTables_recombined]
  exact fun holds => mixed_colors_falsify_event atoms selected selection labeling args a forced
    (mixed_children_of_normalized_labels selected labeling args vOccurs wOccurs different)
    ((colorTables_holds_iff embedding preservesNames labeling).mp holds)

variable [Fintype Var] [∀ x, Fintype (Value x)]

theorem recombination_falsifies_at_bound (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x))
    (labeling : Var → Bool) {x v w : Var}
    (args : (p : Var) → graph.parent p x → Term Value graph p)
    {a : Value x} (forced : chooseForcedValue atoms (.mechanism x args) = some a)
    (vOccurs : UsesMechanism v (normalizeProper (chooseForcedValue atoms) (.mechanism x args)))
    (wOccurs : UsesMechanism w (normalizeProper (chooseForcedValue atoms) (.mechanism x args)))
    (different : labeling v ≠ labeling w) :
    ∃ first second : ResponseState Value graph,
      termEventHolds (tableModel Value graph) first atoms ∧
      termEventHolds (tableModel Value graph) second atoms ∧
      ¬ termEventHolds (tableModel Value graph)
        (fun x => if labeling x then second x else first x) atoms := by
  obtain ⟨embedding, preservesNames⟩ := exists_actualAlphabetEmbeddings atoms consistent room
  exact recombination_falsifies embedding preservesNames (chooseForcedValue atoms)
    (chooseForcedValue_correct consistent) labeling args forced vOccurs wOccurs different

#print axioms colorTables_recombined
#print axioms recombination_falsifies
#print axioms recombination_falsifies_at_bound

end CtfLean.TaggedTableRecombination
