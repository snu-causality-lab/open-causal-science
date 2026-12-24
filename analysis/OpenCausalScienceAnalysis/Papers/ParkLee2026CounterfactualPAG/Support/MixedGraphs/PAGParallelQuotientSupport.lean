import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelSharedBlocks

/-! A predecessor chain in the stable quotient lifts to raw copies from
the designated queried copy, even when possible-parent arcs have cycles. -/

namespace CtfLean.PAGParallelQuotientSupport

open WorldTerms IntrinsicSinks PAGParallelSharedBlocks

universe v
variable {V : Type} {Value : V → Type v} {n : Nat}
variable {plan : WorldPlan Value n} {B : V → Type}

abbrev Copy (plan : WorldPlan Value n) := (x : V) × Available plan x
abbrev CommonBlock (B : V → Type) := (x : V) × B x

def commonBlock (blocks : Blocks plan B) (copy : Copy plan) : CommonBlock B :=
  ⟨copy.1, blocks copy.1 copy.2⟩

/-- A parent's resolved input is a structural copy. Hard literal inputs do
not introduce predecessor nodes. -/
def rawEdge (possible : V → V → Prop) (source target : Copy plan) : Prop :=
  possible source.1 target.1 ∧ resolveInput plan target.2.val source.1 = .inr source.2

def quotientEdge (blocks : Blocks plan B) (possible : V → V → Prop)
    (first last : CommonBlock B) : Prop :=
  ∃ source target : Copy plan, rawEdge possible source target ∧
    commonBlock blocks source = first ∧ commonBlock blocks target = last

private theorem raw_edge_lifts_to_representative (blocks : Blocks plan B) (possible : V → V → Prop)
    (stable : StableSignatures blocks possible) {source target alternate : Copy plan}
    (edge : rawEdge possible source target) (sameTarget : commonBlock blocks target = commonBlock blocks alternate) :
    ∃ other : Copy plan, rawEdge possible other alternate ∧ commonBlock blocks other = commonBlock blocks source := by
  obtain ⟨p, provider⟩ := source
  obtain ⟨x, oldWorld⟩ := target
  obtain ⟨y, newWorld⟩ := alternate
  have sortEq : x = y := congrArg Sigma.fst sameTarget
  subst y
  have blockEq : blocks x oldWorld = blocks x newWorld :=
    eq_of_heq (Sigma.mk.inj sameTarget).2
  have signatures := stable x oldWorld newWorld blockEq p edge.1
  unfold inputSignature at signatures
  rw [edge.2] at signatures
  cases resolved : resolveInput plan newWorld.val p with
  | inl hard => simp only [resolved, reduceCtorEq] at signatures
  | inr next =>
    simp only [resolved, Sum.inr.injEq] at signatures
    exact ⟨⟨p, next⟩, ⟨edge.1, resolved⟩, congrArg (Sigma.mk p) signatures.symm⟩

private theorem quotient_walk_lifts (blocks : Blocks plan B) (possible : V → V → Prop)
    (stable : StableSignatures blocks possible) {first last : CommonBlock B}
    (route : Walk (quotientEdge blocks possible) first last)
    (target : Copy plan) (targetBlock : commonBlock blocks target = last) :
    ∃ source : Copy plan, commonBlock blocks source = first ∧ Walk (rawEdge possible) source target := by
  induction route generalizing target with
  | refl => exact ⟨target, targetBlock, .refl _⟩
  | tail beginning step ih =>
    obtain ⟨predecessor, representative, edge, predecessorBlock, representativeBlock⟩ := step
    obtain ⟨actual, lastEdge, actualBlock⟩ := raw_edge_lifts_to_representative blocks possible stable edge
      (representativeBlock.trans targetBlock.symm)
    obtain ⟨source, sourceBlock, initial⟩ := ih actual (actualBlock.trans predecessorBlock)
    exact ⟨source, sourceBlock, .tail initial lastEdge⟩

private theorem raw_walk_quotients (blocks : Blocks plan B) (possible : V → V → Prop)
    {source target : Copy plan} (walk : Walk (rawEdge possible) source target) :
    Walk (quotientEdge blocks possible) (commonBlock blocks source) (commonBlock blocks target) := by
  induction walk with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih ⟨_, _, edge, rfl, rfl⟩

/-- The retained quotient blocks are exactly the images of the raw
predecessors of the designated actual queried copy. -/
theorem quotient_retained_iff_raw_retained (blocks : Blocks plan B) (possible : V → V → Prop)
    (stable : StableSignatures blocks possible) (queried : Copy plan) (candidate : CommonBlock B) :
    Walk (quotientEdge blocks possible) candidate (commonBlock blocks queried) ↔
    ∃ copy : Copy plan, commonBlock blocks copy = candidate ∧ Walk (rawEdge possible) copy queried := by
  constructor
  · intro path
    exact quotient_walk_lifts blocks possible stable path queried rfl
  · rintro ⟨copy, rfl, path⟩
    exact raw_walk_quotients blocks possible path

#print axioms quotient_retained_iff_raw_retained

end CtfLean.PAGParallelQuotientSupport
