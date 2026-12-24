import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGStandardAugmentation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelOneCallEvent

/-! The Step 3 test uses the pairwise pc cover in the induced prefix,
with visibility and definite heads calculated in the original PAG. -/

namespace CtfLean.PAGParallelPrefixPc

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation
open LEGMarkSelection LEGResponseRepresentation LoyalMAGCompletion PAGRootedCompletion
open PAGVisibleColliderTransfer AridInducingPaths NestedIntrinsicClosure
open WorldTerms KernelSemantics FiniteExogenous KernelFactorization
open PAGParallelAncestry PAGParallelSharedBlocks PAGParallelContextEvent
open PAGParallelPrefixMarginals PAGParallelContextRatios PAGParallelOneCallEvent
open PAGKernelNormalization PAGAncestralMarginal SinkKernels PAGParallelFormula

variable {V : Type}

/-- A flag requests an invariant arrowhead. An endpoint whose flag is
false may carry any PAG mark, including a circle. -/
def PcIncidence (reference : Diagram V) (p : V) (atP : Bool) (x : V) (atX : Bool) : Prop :=
  GraphAdj reference p x ∧
    ¬ InvariantVisibility reference p x ∧ ¬ InvariantVisibility reference x p ∧
    (atP = true → InvariantHead reference x p) ∧
    (atX = true → InvariantHead reference p x)

/-- The list records exactly the distinct interior vertices. They both
belong to the induced set and have two definite arrowheads on the path. -/
inductive PcPath (reference : Diagram V) (inside : V → Prop) :
    V → Bool → V → Bool → List V → Prop
  | single : s ≠ t → PcIncidence reference s a t b → PcPath reference inside s a t b []
  | prepend : s ≠ x → s ≠ t → s ∉ middle →
      PcIncidence reference s a x true → inside x → PcPath reference inside x true t b middle →
      PcPath reference inside s a t b (x :: middle)

def PcRelated (reference : Diagram V) (inside : V → Prop) (s t : V) : Prop :=
  inside s ∧ inside t ∧ (s = t ∨ ∃ middle, PcPath reference inside s false t false middle)

/-- The exact Proposition 1 interface of Jaber et al. (2019).
Neither the actual induced district nor the pc path may leave the set. -/
def DistrictsInPc (reference : Diagram V) : Prop :=
  ∀ (actual mag : Diagram V), BaseMAG mag → MarkovEquivalent reference mag → CompatibleWith mag actual →
    ∀ (inside : V → Prop) (s t : V), inside s → inside t →
      Ancestor (WithinSpouse actual inside) s t → PcRelated reference inside s t

theorem actual_parent_is_possible {reference actual mag : Diagram V}
    (refMAG : BaseMAG reference) (targetMAG : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (compatible : CompatibleWith mag actual) {p x : V} (edge : actual.directed p x) :
    possibleParent reference p x := by
  have different : p ≠ x := by
    intro same
    subst x
    exact compatible.acyclic edge (.refl p)
  have induced : mag.directed p x := (compatible.projects.directed p x).mp
    ⟨⟨false, true, [], .single different (.inl ⟨rfl, rfl, edge⟩)⟩, .tail (.refl p) edge⟩
  refine ⟨(equivalent_same_skeleton refMAG targetMAG equiv p x).mpr (.inl induced), ?_⟩
  intro invariant
  rcases invariant mag targetMAG equiv with backwards | spouse
  · exact targetMAG.acyclic p x induced (.tail (.refl x) backwards)
  · exact (targetMAG.ancestral x p spouse).2 (.tail (.refl p) induced)

/-- This is the union of the pairwise pc covers of the newly added
bucket's vertices, inside the prefix ending at that bucket. -/
def prefixPcCover (reference : Diagram V) (retained : Finset V)
    (bucketIndex : V → Nat) (i : Nat) (x : V) : Prop :=
  ∃ y ∈ orderedPrefix retained bucketIndex (i + 1), y ∉ orderedPrefix retained bucketIndex i ∧
    PcRelated reference (· ∈ orderedPrefix retained bucketIndex (i + 1)) x y

def prefixTreatmentChild (reference : Diagram V) (retained : Finset V)
    (bucketIndex : V → Nat) (treatment : V) (i : Nat) (x : V) : Prop :=
  prefixPcCover reference retained bucketIndex i x ∧ possibleParent reference treatment x

def PrefixPcAccepts {C : Type} (reference : Diagram V) (retained : Finset V)
    (bucketIndex : V → Nat) (count : Nat) (treatment : V) (level : V → C) : Prop :=
  ∀ i < count, ∀ x y, prefixTreatmentChild reference retained bucketIndex treatment i x →
    prefixTreatmentChild reference retained bucketIndex treatment i y → level x = level y

noncomputable def prefixTreatmentLevel {C : Type} (reference : Diagram V) (retained : Finset V)
    (bucketIndex : V → Nat) (treatment : V) (level : V → C) (fallback : C) (i : Nat) : C := by
  classical
  exact if child : ∃ x, prefixTreatmentChild reference retained bucketIndex treatment i x then
    level (Classical.choose child) else fallback

/-- Step 3 implies the actual context agreement used by the prefix ratio.
The only graph transfer used is the published district-to-pc inclusion. -/
theorem step3_acceptance_implies_district_context {C : Type} {reference actual mag : Diagram V}
    (refMAG : BaseMAG reference) (targetMAG : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (compatible : CompatibleWith mag actual) (pcCover : DistrictsInPc reference)
    (retained : Finset V) (bucketIndex : V → Nat) (count : Nat) (treatment : V)
    (level : V → C) (fallback : C)
    (accepts : PrefixPcAccepts reference retained bucketIndex count treatment level) :
    ∀ i < count, ∀ x, touches actual (orderedPrefix retained bucketIndex (i + 1))
      (orderedPrefix retained bucketIndex i) x → actual.directed treatment x →
      level x = prefixTreatmentLevel reference retained bucketIndex treatment level fallback i := by
  classical
  intro i before x touched arrow
  obtain ⟨inX, y, inY, new, path⟩ := touched
  have candidate : prefixTreatmentChild reference retained bucketIndex treatment i x :=
    ⟨⟨y, inY, new, pcCover actual mag targetMAG equiv compatible _ x y inX inY path⟩,
      actual_parent_is_possible refMAG targetMAG equiv compatible arrow⟩
  have child : ∃ w, prefixTreatmentChild reference retained bucketIndex treatment i w := ⟨x, candidate⟩
  rw [prefixTreatmentLevel, dite_eq_left child]
  exact accepts i before x _ candidate (Classical.choose_spec child)

variable {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
variable [DecidableEq V] [∀ v, Fintype (Value v)] {k : Nat} {B : V → Type}

set_option maxHeartbeats 1500000 in
/-- Equation (parallel formula) after the manuscript's prefix pc test. -/
theorem one_call_formula_of_step3
    (query : ParallelQuery Value k) {reference actual mag : Diagram V}
    (refMAG : BaseMAG reference) (targetMAG : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (compatible : CompatibleWith mag actual) (pcCover : DistrictsInPc reference)
    (blocks : Blocks query.plan B) (stable : StableSignatures blocks (possibleParent reference))
    (parents : ∀ p x, graph.parent p x ↔ actual.directed p x)
    (retained : Finset V)
    (representatives : RetainedRepresentatives query blocks (possibleParent reference) retained)
    (bucketIndex : V → Nat) (count : Nat) (complete : ∀ x ∈ retained, bucketIndex x < count)
    (topological : ∀ p x, p ∈ retained → x ∈ retained → actual.directed p x →
      bucketIndex p ≤ bucketIndex x)
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (independence : ∀ left right, Nonadjacent (Spouses actual) left right →
      Independent (mass law) (model.stateBlock left) (model.stateBlock right))
    (positive : ∀ row, 0 < observedMass model.toModel law row)
    (recovered : Valuation Value → ℝ) (oneKernel : recovered = kernelMass model.toModel law (· ∈ retained))
    (excluded : query.treatment ∉ retained) (level : V → Value query.treatment)
    (hardLabelMatches : ∀ x hx, graph.parent query.treatment x →
      level x = PAGParallelRefinement.hardLabel query (representatives.representative x hx).val)
    (accepts : PrefixPcAccepts reference retained bucketIndex count query.treatment level)
    (row : Valuation Value) :
    marginalOver (retained.erase query.outcome)
        (parallelProduct retained bucketIndex recovered count query.treatment
          (prefixTreatmentLevel reference retained bucketIndex query.treatment level query.hardReceiving))
        (setValue row query.outcome query.outcomeValue) =
      mass law (fun state => worldEventHolds (runWorld (runHard model.toModel state) query.plan) [query.atom]) := by
  have restricts (p x : V) (edge : graph.parent p x) :=
    actual_parent_is_possible refMAG targetMAG equiv compatible ((parents p x).mp edge)
  have contexts := step3_acceptance_implies_district_context refMAG targetMAG equiv compatible pcCover
    retained bucketIndex count query.treatment level query.hardReceiving accepts
  exact one_ordinary_kernel_recovers_parallel_event query blocks _ stable restricts actual parents
    retained representatives bucketIndex count complete topological model law independence positive
    recovered oneKernel excluded level hardLabelMatches _
    (fun i before x inside edge => contexts i before x inside ((parents _ _).mp edge)) row

#print axioms actual_parent_is_possible
#print axioms step3_acceptance_implies_district_context
#print axioms one_call_formula_of_step3

end CtfLean.PAGParallelPrefixPc
