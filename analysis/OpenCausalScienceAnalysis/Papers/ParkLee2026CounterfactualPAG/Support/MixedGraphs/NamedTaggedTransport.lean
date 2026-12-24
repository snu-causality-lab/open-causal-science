import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedAlphabetEmbedding
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonCongruence
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-! Interpret the same tagged symbolic query on any sufficiently large
finite value alphabet preserving its named constants. -/

namespace CtfLean.NamedTaggedTransport

open WorldTerms Congruence TaggedTermModels TaggedAlphabet FiniteExogenous
open ComparisonCongruence (renameAtom)
open DomainExtension (mapTerm)
open CtfLean.Congruence.QuotientModel (appears_argument)

universe u n v e
variable {Var : Type u} {Name : Var → Type n} {Value : Var → Type v} {graph : Graph Var}
variable {Exo : Type e} {atoms : List (TermAtom Name graph)}

abbrev TagEmbedding (atoms : List (TermAtom Name graph)) (Value : Var → Type v) :=
  (x : Var) → Tagged atoms x ↪ Value x

def PreservesNames (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value) : Prop :=
  ∀ x a, Appears atoms (.constant x a) → embed x (literal atoms x a) = names x a

private noncomputable def decode (embed : TagEmbedding atoms Value) (x : Var) (value : Value x) :
    Tagged atoms x := by
  classical
  exact if present : ∃ tag, embed x tag = value then Classical.choose present else none

private theorem decode_embed (embed : TagEmbedding atoms Value) (x : Var) (tag : Tagged atoms x) :
    decode embed x (embed x tag) = tag := by
  classical
  have present : ∃ other, embed x other = embed x tag := ⟨tag, rfl⟩
  unfold decode
  rw [dite_eq_left present]
  exact (embed x).injective (Classical.choose_spec present)

noncomputable def realize (embed : TagEmbedding atoms Value) (model : Model (Tagged atoms) Exo graph) :
    Model Value Exo graph where
  mechanism x state row :=
    embed x (model.mechanism x state (fun p edge => decode embed p (row p edge)))

private theorem actual_mechanism_on_image (embed : TagEmbedding atoms Value)
    (model : Model (Tagged atoms) Exo graph) (state : Exo) (x : Var)
    (row : (p : Var) → graph.parent p x → Tagged atoms p) :
    (realize embed model).mechanism x state (fun p edge => embed p (row p edge)) =
      embed x (model.mechanism x state row) := by
  simp only [realize, decode_embed]

private theorem eval_rename_mechanism (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (model : Model (Tagged atoms) Exo graph) (state : Exo) (x : Var)
    (args : (p : Var) → graph.parent p x → Term Name graph p)
    (matchInputs : ∀ p edge, (mapTerm names (args p edge)).eval (realize embed model) state =
      embed p ((translate atoms (args p edge)).eval model state)) :
    (mapTerm names (.mechanism x args)).eval (realize embed model) state =
      embed x ((translate atoms (.mechanism x args)).eval model state) := by
  simp only [mapTerm, translate, Term.eval]
  rw [show (fun p edge => (mapTerm names (args p edge)).eval (realize embed model) state) =
    (fun p edge => embed p ((translate atoms (args p edge)).eval model state)) from
    funext fun p => funext fun edge => matchInputs p edge, actual_mechanism_on_image]

theorem actual_eval_eq_embedded (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed) (model : Model (Tagged atoms) Exo graph) (state : Exo)
    {x : Var} (term : Term Name graph x) (present : Appears atoms term) :
    (mapTerm names term).eval (realize embed model) state =
      embed x ((translate atoms term).eval model state) := by
  induction term with
  | constant x value => exact (preserves x value present).symm
  | mechanism x args ih =>
    exact eval_rename_mechanism names embed model state x args
      (fun p edge => ih p edge (appears_argument present p edge))

theorem actual_replacement_eq_embedded (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed) (model : Model (Tagged atoms) Exo graph) (state : Exo)
    (selected : ForcedValue Name graph) (selection : IsSelection atoms selected)
    {x : Var} (term : Term Name graph x) (present : Appears atoms term) :
    (mapTerm names (replaceForced selected term)).eval (realize embed model) state =
      embed x ((translate atoms (replaceForced selected term)).eval model state) := by
  induction term with
  | constant x value => exact (preserves x value present).symm
  | mechanism x args ih =>
    cases chosen : selected (.mechanism x args) with
    | none =>
      simp only [replaceForced, chosen]
      exact eval_rename_mechanism names embed model state x _
        (fun p edge => ih p edge (appears_argument present p edge))
    | some value =>
      have named := (derives_appears ((selection (.mechanism x args) value).mp chosen)).2
      simp only [replaceForced, chosen]
      exact (preserves x value named).symm

theorem actual_normalized_eq_embedded (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed) (model : Model (Tagged atoms) Exo graph) (state : Exo)
    (selected : ForcedValue Name graph) (selection : IsSelection atoms selected)
    {x : Var} (term : Term Name graph x) (present : Appears atoms term) :
    (mapTerm names (normalizeProper selected term)).eval (realize embed model) state =
      embed x ((translate atoms (normalizeProper selected term)).eval model state) := by
  cases term with
  | constant x value => exact (preserves x value present).symm
  | mechanism x args =>
    exact eval_rename_mechanism names embed model state x _ (fun p edge =>
      actual_replacement_eq_embedded names embed preserves model state selected selection
        (args p edge) (appears_argument present p edge))

theorem actual_event_iff_tagged (names : (x : Var) → Name x → Value x) (embed : TagEmbedding atoms Value)
    (preserves : PreservesNames names embed)
    (model : Model (Tagged atoms) Exo graph) (state : Exo) :
    termEventHolds (realize embed model) state (atoms.map (renameAtom names)) ↔
      termEventHolds model state (atoms.map (translateAtom atoms)) := by
  constructor
  · intro holds translated member
    obtain ⟨atom, original, rfl⟩ := List.mem_map.mp member
    obtain ⟨leftPresent, rightPresent⟩ := derives_appears (Derives.hypothesis atom original)
    have found := holds (renameAtom names atom) (List.mem_map.mpr ⟨atom, original, rfl⟩)
    change (mapTerm names atom.term).eval (realize embed model) state = names atom.var atom.value at found
    rw [actual_eval_eq_embedded names embed preserves model state atom.term leftPresent,
      ← preserves _ _ rightPresent] at found
    exact (embed atom.var).injective found
  · intro holds renamed member
    obtain ⟨atom, original, rfl⟩ := List.mem_map.mp member
    obtain ⟨leftPresent, rightPresent⟩ := derives_appears (Derives.hypothesis atom original)
    change (mapTerm names atom.term).eval (realize embed model) state = names atom.var atom.value
    rw [actual_eval_eq_embedded names embed preserves model state atom.term leftPresent,
      ← preserves _ _ rightPresent]
    exact congrArg (embed atom.var) (holds (translateAtom atoms atom) (List.mem_map.mpr ⟨atom, original, rfl⟩))

theorem realized_color_table_eq (embed : TagEmbedding atoms Value)
    (first second : Var → Bool) (x : Var) (same : first x = second x) :
    responseState (realize embed (modelFor atoms first)) () x =
      responseState (realize embed (modelFor atoms second)) () x := by
  funext row
  let rowForTag (color : Bool) := mechanismFor atoms (fun _ => color) x
    (fun p edge => decode embed p (row p edge))
  exact congrArg (fun color => embed x (rowForTag color)) same

variable [Fintype Var] [∀ x, Fintype (Name x)] [∀ x, Fintype (Value x)]

theorem exists_tag_embeddings (names : (x : Var) → Name x → Value x)
    (injective : ∀ x, Function.Injective (names x))
    (consistent : ¬ Inconsistent atoms)
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x)) :
    ∃ embed : TagEmbedding atoms Value, PreservesNames names embed := by
  let place (x : Var) : NamedValue atoms x ↪ Value x :=
    ⟨fun a => names x a.val, fun {a b} same => Subtype.ext (injective x same)⟩
  have each x := exists_alphabetEmbedding atoms consistent x (place x) (room x)
  exact ⟨fun x => Classical.choose (each x), fun x a present => Classical.choose_spec (each x) ⟨a, present⟩⟩

#print axioms actual_normalized_eq_embedded
#print axioms actual_event_iff_tagged
#print axioms realized_color_table_eq
#print axioms exists_tag_embeddings

end CtfLean.NamedTaggedTransport
