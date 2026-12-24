import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelRefinement

/-! A retained common-block duplicate originates in the Appendix G
receiving/source or source/source ancestry configurations. -/

namespace CtfLean.PAGParallelRefinementProvenance

open IntrinsicSinks PAGParallelAncestry PAGParallelOccurrences PAGParallelSharedBlocks
open PAGParallelQuotientSupport PAGParallelRefinement
open WorldTerms (WorldPlan)

variable {V : Type} {Value : V → Type} {n k : Nat}

private theorem resolved_when_natural {plan : WorldPlan Value n} {world earlier : Fin n} {x : V}
    {lt : earlier.val < world.val} (assigned : plan world x = .natural earlier lt) :
    resolveInput plan world x = resolveInput plan earlier x := by
  rw [resolveInput.eq_def plan world x]
  split <;> simp_all

variable [DecidableEq V] (query : ParallelQuery Value k)

def queriedCopy : Copy query.plan :=
  ⟨query.outcome, Fin.last k, query.receiver_outcome_unassigned⟩

private theorem receiver_resolves_to_source {x : V} (other : x ≠ query.treatment)
    {source : Fin k} (atSource : query.sourceAt x = some source) :
    resolveInput query.plan (Fin.last k) x =
      .inr ⟨source.castSucc, source_unassigned query source other⟩ := by
  have assigned : query.plan (Fin.last k) x = .natural source.castSucc (by exact source.isLt) := by
    unfold ParallelQuery.plan
    rw [dite_eq_right other, dite_eq_left (show (Fin.last k).val = k from rfl), atSource]
  exact (resolved_when_natural assigned).trans (resolved_when_unassigned (source_unassigned query source other))

private theorem copy_not_treatment (copy : Copy query.plan) : copy.1 ≠ query.treatment := by
  have treatment := query.plan_treatment_only copy.2.val copy.1
  rw [copy.2.property] at treatment
  exact treatment

omit [DecidableEq V] in
private theorem prepend_reach {possible : V → V → Prop} {allowed : V → Prop} {x y z : V}
    (edge : possible x y) (allow : allowed x) (tail : ReachWithin possible allowed y z) :
    ReachWithin possible allowed x z :=
  ((ReachWithin.refl allow).tail edge tail.1).trans tail

private theorem predecessor_has_provenance (possible : V → V → Prop) {previous here : Copy query.plan}
    (edge : rawEdge possible previous here)
    (provenance : RawAncestorCopy query possible here.2.val here.1) :
    RawAncestorCopy query possible previous.2.val previous.1 := by
  have other := copy_not_treatment query previous
  have provider : resolveInput query.plan here.2.val previous.1 = .inr previous.2 := edge.2
  rcases provenance with ⟨world, receiving⟩ | ⟨j, source, world, assigned, before, after⟩
  · rw [world] at provider
    cases atSource : query.sourceAt previous.1 with
    | none =>
      have newCopy := resolved_when_unassigned (receiver_unassigned query other atSource)
      exact .inl ⟨congrArg Subtype.val (Sum.inr.inj (provider.symm.trans newCopy)),
        prepend_reach edge.1 ⟨other, atSource⟩ receiving⟩
    | some source =>
      have newCopy := receiver_resolves_to_source query other atSource
      exact .inr ⟨previous.1, source, congrArg Subtype.val (Sum.inr.inj (provider.symm.trans newCopy)),
        atSource, ReachWithin.refl other,
        prepend_reach edge.1 ⟨other, .inr rfl⟩
          (receiving.weaken (fun _ allowed => ⟨allowed.1, .inl allowed.2⟩))⟩
  · rw [world] at provider
    have newCopy := resolved_when_unassigned (source_unassigned query source other)
    exact .inr ⟨j, source, congrArg Subtype.val (Sum.inr.inj (provider.symm.trans newCopy)), assigned,
      prepend_reach edge.1 other before, after⟩

/-- A raw predecessor of the queried copy has an actual receiving or
active-source provenance in the possible-parent graph. -/
theorem raw_walk_has_provenance (possible : V → V → Prop) {copy : Copy query.plan}
    (route : Walk (rawEdge possible) copy (queriedCopy query)) :
    RawAncestorCopy query possible copy.2.val copy.1 := by
  have backwards {first last : Copy query.plan} (walk : Walk (rawEdge possible) first last) :
      RawAncestorCopy query possible last.2.val last.1 →
      RawAncestorCopy query possible first.2.val first.1 := by
    induction walk with
    | refl => exact id
    | tail _ step earlier => exact fun there => earlier (predecessor_has_provenance query possible step there)
  exact backwards route (.inl ⟨rfl, ReachWithin.refl ⟨query.distinct, query.outcomeUnassigned⟩⟩)

def ReceivingReach (possible : V → V → Prop) (x : V) : Prop :=
  ReachWithin possible (fun v => v ≠ query.treatment ∧ query.sourceAt v = none) x query.outcome

def ActiveSourceReach (possible : V → V → Prop) (x j : V) (source : Fin k) : Prop :=
  query.sourceAt j = some source ∧ ReachWithin possible (· ≠ query.treatment) x j ∧
    ReachWithin possible (fun v => v ≠ query.treatment ∧ (query.sourceAt v = none ∨ v = j)) j query.outcome

/-- The first duplicate split has either a receiving/source conflict or
a conflict between two active hard-only source labels. -/
theorem quotient_duplicate_has_conflicting_ancestry (possible : V → V → Prop)
    (round : Nat) (stable : StableSignatures (refinement query.plan possible round) possible)
    {x : V} (first second : Available query.plan x)
    (left : Walk (quotientEdge (refinement query.plan possible round) possible)
      (commonBlock (refinement query.plan possible round) ⟨x, first⟩)
      (commonBlock (refinement query.plan possible round) (queriedCopy query)))
    (right : Walk (quotientEdge (refinement query.plan possible round) possible)
      (commonBlock (refinement query.plan possible round) ⟨x, second⟩)
      (commonBlock (refinement query.plan possible round) (queriedCopy query)))
    (different : refinement query.plan possible round x first ≠ refinement query.plan possible round x second) :
    ∃ v, possible query.treatment v ∧
      ((ReceivingReach query possible v ∧ ∃ j source,
          ActiveSourceReach query possible v j source ∧ query.hardReceiving ≠ query.hardSource source) ∨
        ∃ j h source other, ActiveSourceReach query possible v j source ∧
          ActiveSourceReach query possible v h other ∧ query.hardSource source ≠ query.hardSource other) := by
  obtain ⟨⟨a, one⟩, oneBlock, oneRoute⟩ := (quotient_retained_iff_raw_retained _ possible stable _ _).mp left
  obtain ⟨⟨b, two⟩, twoBlock, twoRoute⟩ := (quotient_retained_iff_raw_retained _ possible stable _ _).mp right
  have sameA : a = x := congrArg Sigma.fst oneBlock
  have sameB : b = x := congrArg Sigma.fst twoBlock
  subst a b
  have sameFirst : refinement query.plan possible round x one = refinement query.plan possible round x first :=
    eq_of_heq (Sigma.mk.inj oneBlock).2
  have sameSecond : refinement query.plan possible round x two = refinement query.plan possible round x second :=
    eq_of_heq (Sigma.mk.inj twoBlock).2
  obtain ⟨v, leftCopy, rightCopy, leftPath, rightPath, edge, labels⟩ :=
    retained_split_has_distinct_hard_inputs query possible _ round x one two oneRoute twoRoute
      (fun eq => different (sameFirst.symm.trans (eq.trans sameSecond)))
  refine ⟨v, edge, ?_⟩
  rcases raw_walk_has_provenance query possible leftPath with
    ⟨leftWorld, receives⟩ | ⟨j, source, leftWorld, sourceAtJ, sourcePath, activePath⟩
  · rcases raw_walk_has_provenance query possible rightPath with
      ⟨rightWorld, _⟩ | ⟨j, source, rightWorld, sourceAtJ, sourcePath, activePath⟩
    · exact (labels (congrArg (hardLabel query) (leftWorld.trans rightWorld.symm))).elim
    · rw [leftWorld, rightWorld] at labels
      exact .inl ⟨receives, j, source, ⟨sourceAtJ, sourcePath, activePath⟩,
        by simpa only [hardLabel, Fin.lastCases_last, Fin.lastCases_castSucc] using labels⟩
  · rcases raw_walk_has_provenance query possible rightPath with
      ⟨rightWorld, receives⟩ | ⟨h, other, rightWorld, sourceAtH, before, after⟩
    · rw [leftWorld, rightWorld] at labels
      exact .inl ⟨receives, j, source, ⟨sourceAtJ, sourcePath, activePath⟩,
        by simpa only [hardLabel, Fin.lastCases_last, Fin.lastCases_castSucc] using Ne.symm labels⟩
    · rw [leftWorld, rightWorld] at labels
      exact .inr ⟨j, h, source, other, ⟨sourceAtJ, sourcePath, activePath⟩, ⟨sourceAtH, before, after⟩,
        by simpa only [hardLabel, Fin.lastCases_castSucc] using labels⟩

#print axioms raw_walk_has_provenance
#print axioms quotient_duplicate_has_conflicting_ancestry

end CtfLean.PAGParallelRefinementProvenance
