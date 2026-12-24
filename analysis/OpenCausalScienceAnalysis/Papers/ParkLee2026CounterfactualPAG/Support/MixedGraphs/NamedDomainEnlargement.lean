import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ComparisonCongruence
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RelabelFormulas
import Mathlib.Data.Fintype.Sum

/-! Enlarge the domain of a factor counterpair while preserving its names
and adding every other name of the original query. -/

namespace CtfLean.NamedDomainEnlargement

open WorldTerms Congruence DomainExtension ComparisonCongruence CompatibleRelabeling

section Renaming

variable {V : Type} {Name Old New : V → Type} {graph : Graph V}

theorem mapTerm_comp (first : ∀ x, Name x → Old x) (second : ∀ x, Old x → New x)
    {v : V} (term : Term Name graph v) :
    mapTerm second (mapTerm first term) = mapTerm (fun x a => second x (first x a)) term := by
  induction term with
  | constant => rfl
  | mechanism v args ih =>
    simp only [mapTerm]
    congr 1
    funext p edge
    exact ih p edge

theorem mapTerm_eq_of_literal_agreement (first second : ∀ x, Name x → New x)
    {v : V} (term : Term Name graph v)
    (agrees : ∀ x a, Subterm term (.constant x a) → first x a = second x a) :
    mapTerm first term = mapTerm second term := by
  induction term with
  | constant x a =>
    exact congrArg (Term.constant x) (agrees x a (.root _))
  | mechanism x args ih =>
    simp only [mapTerm]
    congr 1
    funext p edge
    exact ih p edge (fun v a below => agrees v a (.argument p edge below))

theorem include_renamed_atoms (atoms : List (TermAtom Name graph))
    (extension : Extension Old New) (oldNames : ∀ x, Name x → Old x) (newNames : ∀ x, Name x → New x)
    (agrees : ∀ x a, Appears atoms (.constant x a) → extension.embed x (oldNames x a) = newNames x a) :
    (atoms.map (renameAtom oldNames)).map (includeAtom extension) = atoms.map (renameAtom newNames) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro atom present
  change (⟨atom.var, mapTerm extension.embed (mapTerm oldNames atom.term),
    extension.embed atom.var (oldNames atom.var atom.value)⟩ : TermAtom New graph) =
    ⟨atom.var, mapTerm newNames atom.term, newNames atom.var atom.value⟩
  rw [mapTerm_comp, mapTerm_eq_of_literal_agreement _ newNames atom.term
    (fun x a below => agrees x a ⟨atom, present, .inl below⟩),
    agrees atom.var atom.value ⟨atom, present, .inr (.root _)⟩]

end Renaming

variable {V : Type} {Name Old : V → Type} {graph : Graph V}
variable (atoms : List (TermAtom Name graph)) (bound : V → ℕ)

abbrev OtherNames (v : V) := {a : Name v // ¬ Appears atoms (.constant v a)}

abbrev Enlarged (old : V → Type) (v : V) :=
  old v ⊕ (OtherNames atoms v ⊕ Fin (max 2 (bound v)))

def oldEmbedding (v : V) : Old v ↪ Enlarged atoms bound Old v where
  toFun := Sum.inl
  inj' := fun _ _ eq => Sum.inl.inj eq

def FactorNamesAreDistinct (oldNames : ∀ x, Name x → Old x) : Prop :=
  ∀ x a b, Appears atoms (.constant x a) → Appears atoms (.constant x b) →
    oldNames x a = oldNames x b → a = b

noncomputable def expandedName (oldNames : ∀ x, Name x → Old x) (v : V) (a : Name v) :
    Enlarged atoms bound Old v := by
  classical
  exact if used : Appears atoms (.constant v a) then Sum.inl (oldNames v a) else Sum.inr (Sum.inl ⟨a, used⟩)

theorem expandedName_agrees (oldNames : ∀ x, Name x → Old x) {v : V} {a : Name v}
    (used : Appears atoms (.constant v a)) :
    expandedName atoms bound oldNames v a = oldEmbedding atoms bound v (oldNames v a) := by
  classical
  simp only [expandedName, dite_eq_left used]
  rfl

noncomputable def expandedNames (oldNames : ∀ x, Name x → Old x)
    (distinct : FactorNamesAreDistinct atoms oldNames) (v : V) :
    Name v ↪ Enlarged atoms bound Old v where
  toFun := expandedName atoms bound oldNames v
  inj' := by
    classical
    intro a b same
    by_cases ha : Appears atoms (.constant v a) <;>
      by_cases hb : Appears atoms (.constant v b)
    · exact distinct v a b ha hb (by simpa [expandedName, ha, hb] using same)
    · simp [expandedName, ha, hb] at same
    · simp [expandedName, ha, hb] at same
    · simpa [expandedName, ha, hb] using same

variable [∀ x, Fintype (Name x)] [∀ x, Fintype (Old x)]

noncomputable instance enlargedFintype (v : V) : Fintype (Enlarged atoms bound Old v) := by
  classical
  let _ : Fintype (OtherNames atoms v) := Fintype.ofFinite _
  unfold Enlarged
  infer_instance

theorem enlarged_card_at_least (v : V) :
    max 2 (bound v) ≤ Fintype.card (Enlarged atoms bound Old v) := by
  let pad (i : Fin (max 2 (bound v))) : Enlarged atoms bound Old v := Sum.inr (Sum.inr i)
  have injective : Function.Injective pad := fun _ _ eq => Sum.inr.inj (Sum.inr.inj eq)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective pad injective

variable [Fintype V] {bidirected : V → V → Prop} {Experiment : Type}

theorem factor_counterpair_on_named_enlargement
    (experiments : Experiment → List V) (reference : Valuation Old)
    (oldNames : ∀ x, Name x → Old x) (distinct : FactorNamesAreDistinct atoms oldNames)
    (first second : RealWeights.PositiveModel.{0, 0} Old graph bidirected)
    (same : RealWeights.supplied experiments first = RealWeights.supplied experiments second)
    (contrast : eventProbability first.mechanism.toModel first.law (atoms.map (renameAtom oldNames)) ≠
      eventProbability second.mechanism.toModel second.law (atoms.map (renameAtom oldNames))) :
    ∃ largerFirst largerSecond : RealWeights.PositiveModel.{0, 0} (Enlarged atoms bound Old) graph bidirected,
      RealWeights.supplied experiments largerFirst = RealWeights.supplied experiments largerSecond ∧
      eventProbability largerFirst.mechanism.toModel largerFirst.law
          (atoms.map (renameAtom (fun x a => expandedNames atoms bound oldNames distinct x a))) ≠
        eventProbability largerSecond.mechanism.toModel largerSecond.law
          (atoms.map (renameAtom (fun x a => expandedNames atoms bound oldNames distinct x a))) := by
  let extension := extensionOfEmbedding (oldEmbedding atoms bound) reference
  obtain ⟨largerFirst, largerSecond, agreement, contrast⟩ := unconditional_persistence extension
    experiments first second (atoms.map (renameAtom oldNames)) same contrast
  have sameAtoms := include_renamed_atoms atoms extension oldNames
    (fun x a => expandedNames atoms bound oldNames distinct x a)
    (fun x a used => (expandedName_agrees atoms bound oldNames used).symm)
  rw [sameAtoms] at contrast
  exact ⟨largerFirst, largerSecond, agreement, contrast⟩

#print axioms include_renamed_atoms
#print axioms enlarged_card_at_least
#print axioms factor_counterpair_on_named_enlargement

end CtfLean.NamedDomainEnlargement
