import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.NamedTaggedFactorBridge
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RenamedFactorProduct
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.EventIrreducibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.TermEventPolynomials

/-! At the symbolic tag bound, the same normalized block formulas give
the irreducible probability factors on every actual finite alphabet. -/

namespace CtfLean.NamedNormalizedEventFactors

open WorldTerms Congruence FiniteExogenous
open TaggedAlphabet NamedTaggedTransport NamedTaggedWitnesses NamedTaggedFactorBridge
open NormalizedComponentAtoms NormalizedEventFactorization BidirectedCartesianMerge
open ComparisonCongruence (renameAtom)
open RenamedFactorProduct EventIrreducibility TermEventPolynomials RestrictedResponseEventPolynomials
open scoped BigOperators

variable {V : Type} [Fintype V] [DecidableEq V] {Name Value : V → Type} {graph : Graph V}
variable (atoms : List (TermAtom Name graph)) (names : (x : V) → Name x → Value x)
variable (bidirected : V → V → Prop) (reference : Valuation Value)
variable [∀ x, Fintype (Value x)]
variable [∀ x, Fintype (ResponseTable Value graph x)]
variable [∀ x, DecidableEq (ResponseTable Value graph x)]

local notation "Event" => actualEvent atoms names
local notation "SymbolicBlocks" => Finpartition.parts (mergedComponents atoms bidirected)

noncomputable def instantiatedBlock (block : Finset V) : List (TermAtom Value graph) :=
  (blockAtoms atoms (fun x => x ∈ block)).map (renameAtom names)

local notation "FactorAtoms" => instantiatedBlock atoms names

theorem instantiated_factor_polynomial_eq_projection (consistent : ¬ Inconsistent atoms)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atLeastTwo : ∀ x, 1 < Fintype.card (Value x))
    (nonempty : ∃ tables, Event tables)
    {block : Finset V} (listed : block ∈ SymbolicBlocks) :
    termEventPolynomial bidirected reference (FactorAtoms block) =
      projectionPolynomial reference bidirected Event block := by
  unfold termEventPolynomial
  have lifted :
      (fun tables => termEventHolds (tableModel Value graph) tables (FactorAtoms block)) =
        fun tables => IndependentResponseFactors.projectedEvent Event block
          (restrictTables block tables) := by
    funext tables
    exact propext (renamed_projection_iff_block_atoms atoms names bidirected consistent nonempty listed tables).symm
  rw [lifted, projectionPolynomial]
  exact eventPolynomial_eq_restricted (bidirected := bidirected) reference symmetric atLeastTwo block
    (IndependentResponseFactors.projectedEvent Event block)

variable [∀ x, Fintype (Name x)]

/-- The partition and its normalized atom lists depend only on the
symbolic query. At the tag bound, interpreting the names in any actual
alphabet gives the irreducible event-polynomial factors. -/
theorem renamed_normalized_event_irreducible_factorization
    (consistent : ¬ Inconsistent atoms) (injective : ∀ x, Function.Injective (names x))
    (room : ∀ x, namedValueCount atoms x + 2 * unnamedClassCount atoms x + 1 ≤ Fintype.card (Value x))
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (atLeastTwo : ∀ x, 1 < Fintype.card (Value x)) :
    termEventPolynomial bidirected reference (atoms.map (renameAtom names)) =
      ∏ block ∈ SymbolicBlocks, termEventPolynomial bidirected reference (FactorAtoms block) ∧
    ∀ block ∈ SymbolicBlocks,
      Irreducible (termEventPolynomial bidirected reference (FactorAtoms block)) ∧
      ∃ tables, termEventHolds (tableModel Value graph) tables (FactorAtoms block) := by
  obtain ⟨embedding, preserves⟩ := exists_tag_embeddings names injective consistent room
  let seed := colorTables embedding (fun _ => false)
  have accepted : Event seed := uniform_tables_accepted names embedding preserves false
  have nonempty : ∃ tables, Event tables := ⟨seed, accepted⟩
  obtain ⟨actual, actualCartesian, actualMinimal, sameParts⟩ :=
    symbolic_finest_of_actual_event atoms names consistent embedding preserves bidirected
  obtain ⟨finest, cartesian, minimal, product, irreducible⟩ :=
    irreducible_response_event_factorization reference bidirected symmetric atLeastTwo Event nonempty
  have sameFinest : finest = actual := le_antisymm (minimal _ actualCartesian) (actualMinimal _ cartesian)
  subst finest
  change (merge actual bidirected).parts = SymbolicBlocks at sameParts
  rw [sameParts] at product irreducible
  constructor
  · exact product.trans (Finset.prod_congr rfl fun block listed =>
      (instantiated_factor_polynomial_eq_projection atoms names bidirected reference consistent
        symmetric atLeastTwo nonempty listed).symm)
  · intro block listed
    constructor
    · rw [instantiated_factor_polynomial_eq_projection atoms names bidirected reference consistent
        symmetric atLeastTwo nonempty listed]
      exact irreducible block listed
    · refine ⟨seed, (renamed_projection_iff_block_atoms atoms names bidirected consistent nonempty listed seed).mp ?_⟩
      exact ⟨seed, accepted, rfl⟩

#print axioms instantiated_factor_polynomial_eq_projection
#print axioms renamed_normalized_event_irreducible_factorization

end CtfLean.NamedNormalizedEventFactors
