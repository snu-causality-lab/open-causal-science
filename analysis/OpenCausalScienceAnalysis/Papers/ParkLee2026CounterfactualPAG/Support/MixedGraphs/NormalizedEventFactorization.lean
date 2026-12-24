import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TaggedEventFactorBridge
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NormalizedProjectionFactors
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EventIrreducibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermEventPolynomials

/-! The normalized conjunctions on the bidirected merges of the
syntactic hypergraph are the irreducible event probability factors. -/

namespace CtfLean.NormalizedEventFactorization

open WorldTerms Congruence FiniteExogenous
open BidirectedCartesianMerge NormalizedHypergraph TaggedAlphabet
open TaggedTermModels TaggedTableRecombination TaggedEventFactorBridge
open NormalizedComponentAtoms NormalizedProjectionFactors
open TermEventPolynomials EventIrreducibility RestrictedResponseEventPolynomials
open scoped BigOperators

variable {V : Type} [DecidableEq V] {Value : V → Type} {graph : Graph V}

private theorem merge_copy {active target : Finset V} (partition : Finpartition active)
    (same : active = target) (bidirected : V → V → Prop) :
    (merge partition bidirected).copy same = merge (partition.copy same) bidirected := by
  subst target
  rfl

variable [Fintype V] [∀ v, Fintype (Value v)]
variable (atoms : List (TermAtom Value graph)) (bidirected : V → V → Prop)

noncomputable def mergedComponents : Finpartition (normalVariables (chooseForcedValue atoms)) :=
  merge (components (chooseForcedValue atoms)) bidirected

theorem relevant_merge_parts_eq_syntax (consistent : ¬ Inconsistent atoms)
    (room : ∀ v, namedValueCount atoms v + 2 * unnamedClassCount atoms v + 1 ≤ Fintype.card (Value v)) :
    (merge (relevantComponents atoms consistent room) bidirected).parts =
      (mergedComponents atoms bidirected).parts := by
  unfold relevantComponents mergedComponents
  rw [← merge_copy]
  rfl

variable [∀ v, Fintype (ResponseTable Value graph v)]
variable [∀ v, DecidableEq (ResponseTable Value graph v)]
variable (reference : Valuation Value)

theorem block_termPolynomial_eq_projection (consistent : ¬ Inconsistent atoms)
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v))
    (nonempty : ∃ tables, termEvent atoms tables)
    {block : Finset V} (listed : block ∈ (mergedComponents atoms bidirected).parts) :
    termEventPolynomial bidirected reference (blockAtoms atoms (fun v => v ∈ block)) =
      projectionPolynomial reference bidirected (termEvent atoms) block := by
  unfold termEventPolynomial
  have lifted :
      (fun tables => termEventHolds (tableModel Value graph) tables (blockAtoms atoms (fun v => v ∈ block))) =
        fun tables => IndependentResponseFactors.projectedEvent (termEvent atoms) block
          (restrictTables block tables) := by
    funext tables
    apply propext
    have same := projection_iff_blockAtoms atoms consistent nonempty
      (mergedComponents atoms bidirected) (base_refines_merge _ bidirected) listed tables
    constructor
    · intro accepted
      obtain ⟨source, holds, agrees⟩ := same.mpr accepted
      exact ⟨source, holds, funext fun v => (agrees v.val v.property).symm⟩
    · rintro ⟨source, holds, projection⟩
      exact same.mp ⟨source, holds, fun v used => (congrFun projection ⟨v, used⟩).symm⟩
  rw [lifted, projectionPolynomial]
  exact eventPolynomial_eq_restricted (bidirected := bidirected) reference symmetric atLeastTwo block
    (IndependentResponseFactors.projectedEvent (termEvent atoms) block)

/-- At the tag bound, the full event polynomial factors as the product
of the irreducible probability polynomials of the normalized component
conjunctions, after merging the components across bidirected edges. -/
theorem normalized_event_irreducible_factorization
    (consistent : ¬ Inconsistent atoms)
    (room : ∀ v, namedValueCount atoms v + 2 * unnamedClassCount atoms v + 1 ≤ Fintype.card (Value v))
    (symmetric : ∀ v w, bidirected v w → bidirected w v)
    (atLeastTwo : ∀ v, 1 < Fintype.card (Value v)) :
    termEventPolynomial bidirected reference atoms =
      ∏ block ∈ (mergedComponents atoms bidirected).parts,
        termEventPolynomial bidirected reference (blockAtoms atoms (fun v => v ∈ block)) ∧
    ∀ block ∈ (mergedComponents atoms bidirected).parts,
      Irreducible (termEventPolynomial bidirected reference (blockAtoms atoms (fun v => v ∈ block))) := by
  obtain ⟨embedding, preservesNames⟩ := exists_actualAlphabetEmbeddings atoms consistent room
  have accepted : ∃ tables, termEvent atoms tables :=
    ⟨colorTables embedding (fun _ => false),
      (colorTables_holds_iff embedding preservesNames _).mpr (single_color_satisfies atoms false)⟩
  obtain ⟨someFinest, cartesian, minimal, product, irreducible⟩ :=
    irreducible_response_event_factorization reference bidirected symmetric atLeastTwo
      (termEvent atoms) accepted
  have syntaxFinest := relevantComponents_are_finest atoms consistent room
  have sameFinest : someFinest = relevantComponents atoms consistent room :=
    le_antisymm (minimal _ syntaxFinest.1) (syntaxFinest.2 _ cartesian)
  subst someFinest
  have sameParts := relevant_merge_parts_eq_syntax atoms bidirected consistent room
  rw [sameParts] at product irreducible
  constructor
  · exact product.trans (Finset.prod_congr rfl fun block listed =>
      (block_termPolynomial_eq_projection atoms bidirected reference consistent
        symmetric atLeastTwo accepted listed).symm)
  · intro block listed
    rw [block_termPolynomial_eq_projection atoms bidirected reference consistent
      symmetric atLeastTwo accepted listed]
    exact irreducible block listed

#print axioms block_termPolynomial_eq_projection
#print axioms normalized_event_irreducible_factorization

end CtfLean.NormalizedEventFactorization
