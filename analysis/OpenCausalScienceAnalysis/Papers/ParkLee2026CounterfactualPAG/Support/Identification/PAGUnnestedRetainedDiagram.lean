import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedFreeOutputSum
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGParallelSuccessExpression

/-! Turn the stable named quotient into the manuscript's one-response
retained set. Its induced graph is that of the selected compatible
diagram. The blocks contribute typed symbolic output and input terms. -/
namespace CtfLean.PAGUnnestedRetainedDiagram

open WorldTerms BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGResponseRepresentation LoyalMAGCompletion PAGVisibleColliderTransfer
open PAGUnnestedNamedRefinement PAGUnnestedBlockRetention
open PAGParallelSharedBlocks (Available Blocks resolveInput)
open PAGOneValueFeasibility (OneValue)
open PAGParallelPrefixMarginals PAGAncestralMarginal PAGParallelPrefixPc
open PAGSemanticCircleBuckets PAGOrdinaryBoundaryRemoval PAGRootedCompletion
open FiniteExogenous NestedIntrinsicClosure

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
variable {possible : V → V → Prop} {graph : Graph V}
variable {reference actual mag : Diagram V}

noncomputable def retainedVertices (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (possible : V → V → Prop) : Finset V := by
  classical
  exact Finset.univ.filter fun x => ∃ b, Retained atoms blocks possible x b

theorem vertex_retained_iff (x : V) :
    x ∈ retainedVertices atoms blocks possible ↔ ∃ b, Retained atoms blocks possible x b := by
  classical
  simp [retainedVertices]

def OnePerVariable (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (possible : V → V → Prop) : Prop :=
  ∀ x (b c : B x), Retained atoms blocks possible x b → Retained atoms blocks possible x c → b = c

noncomputable def selectedBlock (x : V) (kept : x ∈ retainedVertices atoms blocks possible) : B x :=
  Classical.choose ((vertex_retained_iff x).mp kept)

theorem selected_retained (x : V) (kept : x ∈ retainedVertices atoms blocks possible) :
    Retained atoms blocks possible x (selectedBlock x kept) :=
  Classical.choose_spec ((vertex_retained_iff x).mp kept)

noncomputable def selectedCopy (x : V) (kept : x ∈ retainedVertices atoms blocks possible) :
    Available plan x :=
  representative (selected_retained x kept)

theorem selected_copy_block (x : V) (kept : x ∈ retainedVertices atoms blocks possible) :
    blocks x (selectedCopy x kept) = selectedBlock x kept :=
  representative_block (selected_retained x kept)

theorem selected_copy_retained (x : V) (kept : x ∈ retainedVertices atoms blocks possible) :
    Retained atoms blocks possible x (blocks x (selectedCopy x kept)) :=
  (selected_copy_block x kept).symm ▸ selected_retained x kept

noncomputable def outputTerm (x : V) (kept : x ∈ retainedVertices atoms blocks possible) : Value x ⊕ B x :=
  outputLabel atoms blocks x (selectedBlock x kept)

noncomputable def inputTerm (p x : V) (kept : x ∈ retainedVertices atoms blocks possible) : Value p ⊕ B p :=
  inputSignature atoms blocks (selectedCopy x kept).val p

def MatchesOutput (p x : V) (kept : x ∈ retainedVertices atoms blocks possible) : Prop :=
  ∃ hp : p ∈ retainedVertices atoms blocks possible, inputTerm p x kept = outputTerm p hp

theorem natural_input_matches_retained_output (unique : OnePerVariable atoms blocks possible)
    {p x : V} (kept : x ∈ retainedVertices atoms blocks possible) (edge : possible p x)
    {source : Available plan p} (origin : resolveInput plan (selectedCopy x kept).val p = .inr source) :
    MatchesOutput p x kept := by
  have included := natural_parent_retained (selectedCopy x kept) source (selected_copy_retained x kept) edge origin
  have parent := (vertex_retained_iff p).mpr ⟨blocks p source,included⟩
  have same := unique p (blocks p source) (selectedBlock p parent) included (selected_retained p parent)
  exact ⟨parent,by simp only [inputTerm,inputSignature,origin,outputTerm,same]⟩

/-- A failed output match, including an absent retained parent, comes from
an unmatched hard literal. This is the exact structural implication used
by the invisible-input necessity branch. -/
theorem mismatch_requires_unmatched_hard (unique : OnePerVariable atoms blocks possible)
    (one : OneValue atoms) (untouched : ∀ atom ∈ atoms, plan atom.world atom.var = .unassigned)
    {p x : V} (kept : x ∈ retainedVertices atoms blocks possible) (edge : possible p x)
    (bad : ¬ MatchesOutput p x kept) :
    ∃ a, resolveInput plan (selectedCopy x kept).val p = .inl a ∧
      ∀ w, (⟨w,p,a⟩ : WorldAtom Value n) ∉ atoms := by
  cases actual : resolveInput plan (selectedCopy x kept).val p with
  | inr source => exact (bad (natural_input_matches_retained_output unique kept edge actual)).elim
  | inl a =>
    refine ⟨a,rfl,?_⟩
    intro w member
    let copy : Available plan p := ⟨w,untouched ⟨w,p,a⟩ member⟩
    have retained := original_atom_retained (atoms := atoms) (blocks := blocks) (possible := possible) copy member
    have hp := (vertex_retained_iff p).mpr ⟨blocks p copy,retained⟩
    have same := unique p (blocks p copy) (selectedBlock p hp) retained (selected_retained p hp)
    have named := queried_output_named atoms one blocks p copy a member
    apply bad
    exact ⟨hp,by simp only [inputTerm,inputSignature,actual,outputTerm,← same,named]⟩

abbrev RetainedVertex (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B) (possible : V → V → Prop) :=
  ↥(retainedVertices atoms blocks possible)

def selectedInducedDiagram (d : Diagram V) (scope : Finset V) : Diagram ↥scope :=
  ⟨fun p x => d.directed p.val x.val,fun p x => d.bidirected p.val x.val⟩

def selectedInducedGraph (g : Graph V) (scope : Finset V) : Graph ↥scope :=
  ⟨fun p x => g.parent p.val x.val,fun x => g.rank x.val,by intro p x edge; exact g.parentBefore edge⟩

theorem selected_parent_exact (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (p x : RetainedVertex atoms blocks possible) :
    (selectedInducedGraph graph (retainedVertices atoms blocks possible)).parent p x ↔
      (selectedInducedDiagram actual (retainedVertices atoms blocks possible)).directed p x :=
  parents p.val x.val

theorem selected_spouse_exact (p x : RetainedVertex atoms blocks possible) :
    (selectedInducedDiagram actual (retainedVertices atoms blocks possible)).bidirected p x ↔
      actual.bidirected p.val x.val :=
  Iff.rfl

theorem selected_actual_parent_retained_or_external (ref : BaseMAG reference) (selected : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    {p x : V} (child : x ∈ retainedVertices atoms blocks (possibleParent reference))
    (edge : graph.parent p x) :
    possibleParent reference p x ∧
      (p ∈ retainedVertices atoms blocks (possibleParent reference) ∨
       ∃ a, inputTerm (possible := possibleParent reference) p x child = .inl a) := by
  classical
  have arc := actual_parent_is_possible ref selected equiv adm ((parents p x).mp edge)
  refine ⟨arc,?_⟩
  by_cases stays : p ∈ retainedVertices atoms blocks (possibleParent reference)
  · exact .inl stays
  · right
    cases origin : resolveInput plan (selectedCopy x child).val p with
    | inl a => exact ⟨a,by simp only [inputTerm,inputSignature,origin]⟩
    | inr source =>
      have kept := natural_parent_retained (selectedCopy x child) source (selected_copy_retained x child) arc origin
      exact (stays ((vertex_retained_iff p).mpr ⟨blocks p source,kept⟩)).elim

def CircleEdge (reference : Diagram V) (p x : V) : Prop :=
  GraphAdj reference p x ∧ CirclePair reference p x

structure BoundaryPass (reference : Diagram V) (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B) :
    Prop where
  whole : IsWhole (bucketOf reference) (retainedVertices atoms blocks (possibleParent reference))
  invisible : ∀ p x (hx : x ∈ retainedVertices atoms blocks (possibleParent reference)),
    possibleParent reference p x → ¬ InvariantVisibility reference p x → MatchesOutput p x hx
  circle : ∀ p x (hx : x ∈ retainedVertices atoms blocks (possibleParent reference)),
    CircleEdge reference p x → MatchesOutput p x hx

theorem external_actual_parent_visible (ref : BaseMAG reference) (selected : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (test : BoundaryPass reference atoms blocks)
    {p x : V} (outer : p ∉ retainedVertices atoms blocks (possibleParent reference))
    (inner : x ∈ retainedVertices atoms blocks (possibleParent reference)) (arrow : actual.directed p x) :
    InvariantVisibility reference p x := by
  classical
  by_contra hidden
  obtain ⟨included,_⟩ := test.invisible p x inner
    (actual_parent_is_possible ref selected equiv adm arrow) hidden
  exact outer included

theorem actual_prefix_is_ancestral (ref : BaseMAG reference) (selected : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (adm : CompatibleWith mag actual)
    (rank : Quotient (circleSetoid reference) → Nat)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x)) (i : Nat) :
    RandomAncestral actual (· ∈ retainedVertices atoms blocks (possibleParent reference))
      (· ∈ orderedPrefix (retainedVertices atoms blocks (possibleParent reference)) (rank ∘ bucketOf reference) i) := by
  apply ordered_prefix_is_ancestral
  intro p x _ _ arrow
  by_cases same : bucketOf reference p = bucketOf reference x
  · exact le_of_eq (congrArg rank same)
  · exact le_of_lt (order p x (actual_parent_is_possible ref selected equiv adm arrow) same)

#print axioms natural_input_matches_retained_output
#print axioms mismatch_requires_unmatched_hard
#print axioms selected_parent_exact
#print axioms external_actual_parent_visible
#print axioms actual_prefix_is_ancestral

end CtfLean.PAGUnnestedRetainedDiagram
