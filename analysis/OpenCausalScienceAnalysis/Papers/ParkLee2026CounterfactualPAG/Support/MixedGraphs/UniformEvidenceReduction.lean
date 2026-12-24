import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedDomainEnlargement
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedFactorCancellation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermRatioSemantics

/-! The graph-uniform reduction uses all-domain factor identities on the
sufficient side and enlarges any surviving factor counterpair on the
necessary side. The large-domain factor criterion is a separate premise. -/

namespace CtfLean.UniformEvidenceReduction

open WorldTerms ComparisonCongruence NamedDomainEnlargement TermRatioSemantics
open NormalizedFactorCancellation CompatibleRelabeling

variable {V : Type} {Name : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable {Experiment : Type}

structure NamedAlphabet (Name : V → Type) where
  carrier : V → Type
  finite : ∀ x, Fintype (carrier x)
  reference : Valuation carrier
  interpret : ∀ x, Name x → carrier x

instance alphabetFintype (alphabet : NamedAlphabet Name) (x : V) : Fintype (alphabet.carrier x) :=
  alphabet.finite x

def NamesPreserved (alphabet : NamedAlphabet Name) : Prop :=
  ∀ x, Function.Injective (alphabet.interpret x)

private abbrev ModelOn (alphabet : NamedAlphabet Name) (graph : Graph V) (bidirected : V → V → Prop) :=
  RealWeights.PositiveModel.{0, 0} alphabet.carrier graph bidirected

def FactorIdentifiable (alphabet : NamedAlphabet Name) (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : List (TermAtom Name graph)) : Prop :=
  CtfLean.Identifiable (RealWeights.supplied experimentNodes)
    (fun (_ : ModelOn alphabet graph bidirected) => True)
    (fun m => termProbability m (atoms.map (renameAtom alphabet.interpret)))

def ConditionalIdentifiable (alphabet : NamedAlphabet Name) (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (outcome evidence : List (TermAtom Name graph)) : Prop :=
  CtfLean.Identifiable (RealWeights.supplied experimentNodes)
    (fun (m : ModelOn alphabet graph bidirected) =>
      0 < termProbability m (evidence.map (renameAtom alphabet.interpret)))
    (fun m => termProbability m ((outcome ++ evidence).map (renameAtom alphabet.interpret)) /
      termProbability m (evidence.map (renameAtom alphabet.interpret)))

def UniformFactorIdentifiable (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (atoms : List (TermAtom Name graph)) : Prop :=
  ∀ alphabet : NamedAlphabet Name,
    FactorNamesAreDistinct atoms alphabet.interpret → FactorIdentifiable alphabet experimentNodes bidirected atoms

def UniformConditionalIdentifiable (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (outcome evidence : List (TermAtom Name graph)) : Prop :=
  ∀ alphabet : NamedAlphabet Name,
    NamesPreserved alphabet → ConditionalIdentifiable alphabet experimentNodes bidirected outcome evidence

theorem uniform_conditional_implies_uniform_factor [Fintype V] [∀ v, Fintype (Name v)]
    (experimentNodes : Experiment → List V) (bidirected : V → V → Prop)
    (outcome evidence factor : List (TermAtom Name graph)) (threshold : V → ℕ)
    (largeDomainNecessity : ∀ alphabet : NamedAlphabet Name, NamesPreserved alphabet →
      (∀ v, max 2 (threshold v) ≤ Fintype.card (alphabet.carrier v)) →
      ConditionalIdentifiable alphabet experimentNodes bidirected outcome evidence →
      FactorIdentifiable alphabet experimentNodes bidirected factor)
    (identifiable : UniformConditionalIdentifiable experimentNodes bidirected outcome evidence) :
    UniformFactorIdentifiable experimentNodes bidirected factor := by
  intro small distinct first second _ _ same
  classical
  by_contra difference
  obtain ⟨first', second', same', difference'⟩ := factor_counterpair_on_named_enlargement
    factor threshold experimentNodes small.reference small.interpret distinct first second same difference
  let larger : NamedAlphabet Name :=
    ⟨Enlarged factor threshold small.carrier, fun _ => inferInstance,
      fun v => oldEmbedding factor threshold v (small.reference v),
      fun v a => expandedNames factor threshold small.interpret distinct v a⟩
  have preserved : NamesPreserved larger := fun v =>
    (expandedNames factor threshold small.interpret distinct v).injective
  have room (v : V) : max 2 (threshold v) ≤ Fintype.card (larger.carrier v) :=
    enlarged_card_at_least factor threshold v
  have onLarge := largeDomainNecessity larger preserved room (identifiable larger preserved)
  exact difference' (onLarge (m₁ := first') (m₂ := second') trivial trivial same')

private theorem factorProduct_congr {Label : Type} (labels : Multiset Label)
    {first second : Label → ℝ} (agree : ∀ label ∈ labels, first label = second label) :
    factorProduct first labels = factorProduct second labels := by
  induction labels using Multiset.induction_on with
  | empty => simp
  | cons next rest ih =>
    rw [factorProduct_cons, factorProduct_cons, agree next (Multiset.mem_cons_self _ _)]
    exact congrArg (fun x => second next * x)
      (ih (fun label member => agree label (Multiset.mem_cons_of_mem member)))

theorem conditional_eq_remaining_products {Label : Type} [DecidableEq Label]
    (alphabet : NamedAlphabet Name) (bidirected : V → V → Prop)
    (outcome evidence : List (TermAtom Name graph)) (left right : Multiset Label)
    (probability : ModelOn alphabet graph bidirected → Label → ℝ)
    (m : ModelOn alphabet graph bidirected)
    (numerator : termProbability m ((outcome ++ evidence).map (renameAtom alphabet.interpret)) =
      factorProduct (probability m) left)
    (denominator : termProbability m (evidence.map (renameAtom alphabet.interpret)) =
      factorProduct (probability m) right)
    (positive : 0 < termProbability m (evidence.map (renameAtom alphabet.interpret))) :
    termProbability m ((outcome ++ evidence).map (renameAtom alphabet.interpret)) /
        termProbability m (evidence.map (renameAtom alphabet.interpret)) =
      factorProduct (probability m) (left - right) / factorProduct (probability m) (right - left) := by
  have leftFactorization := product_inter_mul_sub (probability m) left right
  have rightFactorization := product_inter_mul_sub (probability m) right left
  rw [Multiset.inter_comm right left] at rightFactorization
  have commonNonzero : factorProduct (probability m) (left ∩ right) ≠ 0 := by
    intro vanishes
    rw [denominator, rightFactorization, vanishes, zero_mul] at positive
    exact (lt_irrefl 0) positive
  rw [numerator, denominator, leftFactorization, rightFactorization]
  exact CtfLean.cancel_common_factor _ _ _ commonNonzero

theorem conditional_identifiable_of_remaining_factors {Label : Type} [DecidableEq Label]
    (alphabet : NamedAlphabet Name) (experimentNodes : Experiment → List V)
    (bidirected : V → V → Prop) (outcome evidence : List (TermAtom Name graph))
    (left right : Multiset Label) (probability : ModelOn alphabet graph bidirected → Label → ℝ)
    (numerator : ∀ m,
      termProbability m ((outcome ++ evidence).map (renameAtom alphabet.interpret)) =
      factorProduct (probability m) left)
    (denominator : ∀ m, termProbability m (evidence.map (renameAtom alphabet.interpret)) =
      factorProduct (probability m) right)
    (identifiable : ∀ label, label ∈ left - right ∨ label ∈ right - left →
      CtfLean.Identifiable (RealWeights.supplied experimentNodes) (fun _ => True)
        (fun m => probability m label)) :
    ConditionalIdentifiable alphabet experimentNodes bidirected outcome evidence := by
  intro first second firstPositive secondPositive same
  change termProbability first ((outcome ++ evidence).map (renameAtom alphabet.interpret)) /
      termProbability first (evidence.map (renameAtom alphabet.interpret)) =
    termProbability second ((outcome ++ evidence).map (renameAtom alphabet.interpret)) /
      termProbability second (evidence.map (renameAtom alphabet.interpret))
  rw [conditional_eq_remaining_products alphabet bidirected outcome evidence left right probability first
    (numerator first) (denominator first) firstPositive,
    conditional_eq_remaining_products alphabet bidirected outcome evidence left right probability second
      (numerator second) (denominator second) secondPositive]
  have sameLeft := factorProduct_congr (left - right)
    (first := probability first) (second := probability second)
    (fun label member => identifiable label (Or.inl member) trivial trivial same)
  have sameRight := factorProduct_congr (right - left)
    (first := probability first) (second := probability second)
    (fun label member => identifiable label (Or.inr member) trivial trivial same)
  rw [sameLeft, sameRight]

#print axioms uniform_conditional_implies_uniform_factor
#print axioms conditional_eq_remaining_products
#print axioms conditional_identifiable_of_remaining_factors

end CtfLean.UniformEvidenceReduction
