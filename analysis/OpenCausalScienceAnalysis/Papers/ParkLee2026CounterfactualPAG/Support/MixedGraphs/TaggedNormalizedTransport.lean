import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedModelTransport

/-! The normalized terms can contain new mechanism expressions even when all
their literals occur in the original equality constraints. -/

namespace CtfLean.TaggedModelTransport

open WorldTerms Congruence TaggedTermModels
open CtfLean.Congruence.QuotientModel (appears_argument)

universe u v w
variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var} {Exo : Type w}
variable {atoms : List (TermAtom Value graph)}

private theorem eval_translate_mechanism_realize
    (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (model : Model (Tagged atoms) Exo graph) (state : Exo) (x : Var)
    (args : (p : Var) → graph.parent p x → Term Value graph p)
    (agrees : ∀ p edge, (args p edge).eval (realizeModel embedding model) state =
      embedding p ((translate atoms (args p edge)).eval model state)) :
    (.mechanism x args : Term Value graph x).eval (realizeModel embedding model) state =
      embedding x ((translate atoms (.mechanism x args)).eval model state) := by
  simp only [Term.eval, translate]
  rw [show (fun p edge => (args p edge).eval (realizeModel embedding model) state) =
    (fun p edge => embedding p ((translate atoms (args p edge)).eval model state)) from
    funext fun p => funext fun edge => agrees p edge, realizeModel_on_image]

theorem eval_translate_replaceForced_realize
    (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (preservesNames : ∀ x a, Appears atoms (.constant x a) →
      embedding x (literal atoms x a) = a)
    (model : Model (Tagged atoms) Exo graph) (state : Exo)
    (selected : ForcedValue Value graph) (selection : IsSelection atoms selected)
    {x : Var} (term : Term Value graph x) (present : Appears atoms term) :
    (replaceForced selected term).eval (realizeModel embedding model) state =
      embedding x ((translate atoms (replaceForced selected term)).eval model state) := by
  induction term with
  | constant x value => exact (preservesNames x value present).symm
  | mechanism x args ih =>
    cases chosen : selected (.mechanism x args) with
    | none =>
      simp only [replaceForced, chosen]
      exact eval_translate_mechanism_realize embedding model state x _
        (fun p edge => ih p edge (appears_argument present p edge))
    | some value =>
      have literalAppears := (derives_appears ((selection (.mechanism x args) value).mp chosen)).2
      simp only [replaceForced, chosen, Term.eval, translate]
      exact (preservesNames x value literalAppears).symm

/-- Evaluation of a retained normalized equation commutes with the embedding,
including a deterministic tagged model in which a mechanism is overridden. -/
theorem eval_translate_normalizeProper_realize
    (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (preservesNames : ∀ x a, Appears atoms (.constant x a) →
      embedding x (literal atoms x a) = a)
    (model : Model (Tagged atoms) Exo graph) (state : Exo)
    (selected : ForcedValue Value graph) (selection : IsSelection atoms selected)
    {x : Var} (term : Term Value graph x) (present : Appears atoms term) :
    (normalizeProper selected term).eval (realizeModel embedding model) state =
      embedding x ((translate atoms (normalizeProper selected term)).eval model state) := by
  cases term with
  | constant x value => exact (preservesNames x value present).symm
  | mechanism x args =>
    exact eval_translate_mechanism_realize embedding model state x _ (fun p edge =>
      eval_translate_replaceForced_realize embedding preservesNames model state selected selection
        (args p edge) (appears_argument present p edge))

#print axioms eval_translate_replaceForced_realize
#print axioms eval_translate_normalizeProper_realize

end CtfLean.TaggedModelTransport
