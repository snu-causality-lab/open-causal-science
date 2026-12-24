import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedRetainedDiagram

/-! Appendix G, tests 1–3. The prefix pc cover is the original pairwise
cover, and context matching is an identity of typed terms. The separate
circle-input graph lemma is an explicit premise. -/
namespace CtfLean.PAGUnnestedPrefixContexts

open WorldTerms BowDownward LatentProjection MSeparation IntrinsicSinks FiniteExogenous
open LEGMarkSelection LEGResponseRepresentation LoyalMAGCompletion
open PAGParallelSharedBlocks (Blocks)
open PAGUnnestedRetainedDiagram PAGParallelPrefixMarginals PAGParallelPrefixPc
open PAGParallelContextRatios (touches)
open PAGRootedCompletion PAGSemanticCircleBuckets

variable {V : Type} [Fintype V] {Value : V → Type} {n : Nat} {B : V → Type}
variable {plan : WorldPlan Value n} {atoms : List (WorldAtom Value n)} {blocks : Blocks plan B}
variable {reference actual mag : Diagram V}

noncomputable abbrev Scope (reference : Diagram V) (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B) :=
  retainedVertices atoms blocks (possibleParent reference)

abbrev BucketRank (reference : Diagram V) := Quotient (circleSetoid reference) → Nat

def Prefix (reference : Diagram V) (scope : Finset V) (rank : BucketRank reference) (i : Nat) : Finset V :=
  orderedPrefix scope (rank ∘ bucketOf reference) i

def Cover (reference : Diagram V) (scope : Finset V) (rank : BucketRank reference) (i : Nat) (x : V) : Prop :=
  prefixPcCover reference scope (rank ∘ bucketOf reference) i x

abbrev Terms (Value B : V → Type) := (x : V) → Value x ⊕ B x

def ContextMatches (reference : Diagram V) (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (rank : BucketRank reference) (i : Nat) (terms : Terms Value B) : Prop :=
  (∀ x (hx : x ∈ Scope reference atoms blocks),
    Cover reference (Scope reference atoms blocks) rank i x →
    terms x = outputTerm x hx) ∧
  (∀ p x (hx : x ∈ Scope reference atoms blocks),
    Cover reference (Scope reference atoms blocks) rank i x →
    possibleParent reference p x → ¬ CircleEdge reference p x →
    terms p = inputTerm p x hx)

def ContextPass (reference : Diagram V) (atoms : List (WorldAtom Value n)) (blocks : Blocks plan B)
    (rank : BucketRank reference) (count : Nat) : Prop :=
  ∀ i < count, ∃ terms, ContextMatches reference atoms blocks rank i terms

/-- The contrapositive form of lem:polynomial-circle-inputs.
It concerns the selected diagram and exactly the current induced prefix. -/
def CircleInputsInCover (reference actual : Diagram V) (scope : Finset V)
    (rank : BucketRank reference) (count : Nat) : Prop :=
  ∀ i < count, ∀ p x,
    p ∈ Prefix reference scope rank (i + 1) →
    CircleEdge reference p x → actual.directed p x →
    touches actual (Prefix reference scope rank (i + 1)) (Prefix reference scope rank i) x →
    Cover reference scope rank i p

omit [Fintype V] in
theorem circle_same_bucket {p x : V} (circle : CircleEdge reference p x) :
    bucketOf reference p = bucketOf reference x :=
  Quotient.sound (Walk.tail (.refl p) circle)

omit [Fintype V] in
theorem touched_inside {scope : Finset V} {rank : BucketRank reference} {i : Nat} {x : V}
    (touch : touches actual (Prefix reference scope rank (i + 1))
      (Prefix reference scope rank i) x) : x ∈ scope :=
  (Finset.mem_filter.mp touch.1).1

omit [Fintype V] in
theorem district_member_in_cover (ref : BaseMAG reference) (finite : Enumerated V)
    (selected : BaseMAG mag) (equiv : MarkovEquivalent reference mag) (compatible : CompatibleWith mag actual)
    {scope : Finset V} {rank : BucketRank reference} {i : Nat} {x : V}
    (touch : touches actual (Prefix reference scope rank (i + 1))
      (Prefix reference scope rank i) x) : Cover reference scope rank i x := by
  obtain ⟨inX,y,inY,new,path⟩ := touch
  let transfer := finite_actual_class_districts_in_original_pc ref finite
  exact ⟨y,inY,new,transfer actual mag selected equiv compatible _ x y inX inY path⟩

/-- A positive symbolic context test supplies precisely the outputs and
actual parent arguments read by the districts that survive this ratio. -/
theorem tested_context_matches_actual_districts (ref : BaseMAG reference) (finite : Enumerated V)
    (selected : BaseMAG mag) (equiv : MarkovEquivalent reference mag) (compatible : CompatibleWith mag actual)
    (boundary : BoundaryPass reference atoms blocks) (rank : BucketRank reference) (count : Nat)
    (circleInputs : CircleInputsInCover reference actual (Scope reference atoms blocks) rank count)
    (i : Nat) (before : i < count) (terms : Terms Value B)
    (context : ContextMatches reference atoms blocks rank i terms) :
    ∀ x (touch : touches actual (Prefix reference (Scope reference atoms blocks) rank (i + 1))
        (Prefix reference (Scope reference atoms blocks) rank i) x),
      terms x = outputTerm x (touched_inside touch) ∧
        ∀ p, actual.directed p x → terms p = inputTerm p x (touched_inside touch) := by
  obtain ⟨outputs,inputs⟩ := context
  intro x touch
  have hx := touched_inside touch
  have inCover := district_member_in_cover ref finite selected equiv compatible touch
  refine ⟨outputs x hx inCover,?_⟩
  intro p arrow
  by_cases circle : CircleEdge reference p x
  · obtain ⟨hp,equal⟩ := boundary.circle p x hx circle
    have bucketEqual := circle_same_bucket circle
    have inPrefix : p ∈ Prefix reference (Scope reference atoms blocks) rank (i + 1) :=
      Finset.mem_filter.mpr ⟨hp, by
        change rank (bucketOf reference p) < i + 1
        rw [bucketEqual]
        exact (Finset.mem_filter.mp touch.1).2⟩
    have parentCover := circleInputs i before p x inPrefix circle arrow touch
    exact (outputs p hp parentCover).trans equal.symm
  · exact inputs p x hx inCover (actual_parent_is_possible ref selected equiv compatible arrow) circle

noncomputable def testedTerms {rank : BucketRank reference} {count : Nat}
    (passed : ContextPass reference atoms blocks rank count)
    (fallback : Valuation Value) (i : Nat) : Terms Value B :=
  if hi : i < count then Classical.choose (passed i hi) else fun x => .inl (fallback x)

theorem tested_terms_match {rank : BucketRank reference} {count : Nat}
    (passed : ContextPass reference atoms blocks rank count) (fallback : Valuation Value)
    (i : Nat) (before : i < count) : ContextMatches reference atoms blocks rank i (testedTerms passed fallback i) := by
  rw [testedTerms,dite_eq_left before]
  exact Classical.choose_spec (passed i before)

#print axioms district_member_in_cover
#print axioms tested_context_matches_actual_districts

end CtfLean.PAGUnnestedPrefixContexts
