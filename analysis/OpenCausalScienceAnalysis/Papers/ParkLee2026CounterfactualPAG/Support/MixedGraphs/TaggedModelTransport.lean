import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedTermModels
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous
import Mathlib.Logic.Embedding.Basic

/-! Transport the tagged response tables to the actual variable alphabets
without changing the evaluation of occurring names and terms. -/

namespace CtfLean.TaggedModelTransport

open WorldTerms Congruence TaggedTermModels FiniteExogenous
open CtfLean.Congruence.QuotientModel (appears_argument)

universe u v w

variable {Var : Type u} {Value : Var → Type v} {graph : Graph Var} {Exo : Type w}
variable {atoms : List (TermAtom Value graph)}

private noncomputable def decode (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (x : Var) (value : Value x) : Tagged atoms x := by
  classical
  exact if present : ∃ tag, embedding x tag = value then Classical.choose present else none

private theorem decode_embedding (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (x : Var) (tag : Tagged atoms x) : decode embedding x (embedding x tag) = tag := by
  classical
  have present : ∃ preimage, embedding x preimage = embedding x tag := ⟨tag, rfl⟩
  unfold decode
  rw [dite_eq_left present]
  exact (embedding x).injective (Classical.choose_spec present)

/-- Decode each actual input to its tag when it has one and to the error
tag otherwise. Embed the tagged response back into the same alphabet. -/
noncomputable def realizeModel (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (model : Model (Tagged atoms) Exo graph) : Model Value Exo graph where
  mechanism x state inputs :=
    embedding x (model.mechanism x state (fun p edge => decode embedding p (inputs p edge)))

/-- On rows in the embedded alphabet, the new response is the embedding
of the old tagged response on the matching row. -/
theorem realizeModel_on_image (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (model : Model (Tagged atoms) Exo graph) (state : Exo) (x : Var)
    (inputs : (p : Var) → graph.parent p x → Tagged atoms p) :
    (realizeModel embedding model).mechanism x state (fun p edge => embedding p (inputs p edge)) =
      embedding x (model.mechanism x state inputs) := by
  simp only [realizeModel, decode_embedding]

/-- Preserving the occurring literals is sufficient to transport every
occurring structural term. -/
theorem eval_translate_realize (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (preservesNames : ∀ x a, Appears atoms (.constant x a) →
      embedding x (literal atoms x a) = a)
    (model : Model (Tagged atoms) Exo graph) (state : Exo)
    {x : Var} (term : Term Value graph x) (present : Appears atoms term) :
    term.eval (realizeModel embedding model) state = embedding x ((translate atoms term).eval model state) := by
  induction term with
  | constant x value =>
    exact (preservesNames x value present).symm
  | mechanism x args ih =>
    have inputsEq :
        (fun p (edge : graph.parent p x) => (args p edge).eval (realizeModel embedding model) state) =
        (fun p (edge : graph.parent p x) =>
          embedding p ((translate atoms (args p edge)).eval model state)) := by
      funext p edge
      exact ih p edge (appears_argument present p edge)
    simp only [Term.eval, translate]
    rw [inputsEq, realizeModel_on_image]

/-- An actual model satisfies the original term event exactly when its
tagged model satisfies the translated event. -/
theorem termEventHolds_realize_iff (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (preservesNames : ∀ x a, Appears atoms (.constant x a) →
      embedding x (literal atoms x a) = a)
    (model : Model (Tagged atoms) Exo graph) (state : Exo) :
    termEventHolds (realizeModel embedding model) state atoms ↔
      termEventHolds model state (atoms.map (translateAtom atoms)) := by
  constructor
  · intro holds translated member
    obtain ⟨atom, original, rfl⟩ := List.mem_map.mp member
    obtain ⟨termPresent, namePresent⟩ := derives_appears (Derives.hypothesis atom original)
    apply (embedding atom.var).injective
    change embedding atom.var ((translate atoms atom.term).eval model state) =
      embedding atom.var (literal atoms atom.var atom.value)
    rw [← eval_translate_realize embedding preservesNames model state atom.term termPresent,
      preservesNames _ _ namePresent]
    exact holds atom original
  · intro holds atom member
    obtain ⟨termPresent, namePresent⟩ := derives_appears (Derives.hypothesis atom member)
    rw [eval_translate_realize embedding preservesNames model state atom.term termPresent,
      ← preservesNames _ _ namePresent]
    exact congrArg (embedding atom.var) (holds (translateAtom atoms atom)
      (List.mem_map.mpr ⟨atom, member, rfl⟩))

/-- Two colorings that pick the same color at one vertex give that vertex
the same actual response table on its whole alphabet. -/
theorem realizeModelFor_response_eq_of_color (embedding : (x : Var) → Tagged atoms x ↪ Value x)
    (left right : Var → Bool) (x : Var) (same : left x = right x) :
    responseState (realizeModel embedding (modelFor atoms left)) () x =
      responseState (realizeModel embedding (modelFor atoms right)) () x := by
  classical
  funext inputs
  let response (color : Bool) :=
    embedding x (if fit : ∃ out, TaggedFits atoms color out (fun p edge =>
      decode embedding p (inputs p edge)) then
        stamp atoms (termClass atoms (Classical.choose fit).property) color else none)
  exact congrArg response same

#print axioms realizeModel_on_image
#print axioms termEventHolds_realize_iff
#print axioms realizeModelFor_response_eq_of_color

end CtfLean.TaggedModelTransport
