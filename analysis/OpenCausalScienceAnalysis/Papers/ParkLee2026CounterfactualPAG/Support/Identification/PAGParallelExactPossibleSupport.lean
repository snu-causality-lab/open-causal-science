import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelContextEvent

/-! The actual retained quotient in Step 1 has exactly the names reachable
in the possible-parent graph after removing the treatment. -/

namespace CtfLean.PAGParallelExactPossibleSupport

open WorldTerms IntrinsicSinks PAGParallelAncestry PAGParallelSharedBlocks PAGParallelQuotientSupport
open PAGParallelRefinementProvenance PAGParallelContextEvent

variable {V : Type} {Value : V → Type} [DecidableEq V] {k : Nat} {B : V → Type}
variable (query : ParallelQuery Value k)

private theorem copy_is_not_treatment (copy : Copy query.plan) : copy.1 ≠ query.treatment := by
  have sorts := query.plan_treatment_only copy.2.val copy.1
  rw [copy.2.property] at sorts
  exact sorts

private theorem a_nontreatment_input_resolves_to_copy (world : Fin (k + 1))
    {x : V} (untreated : x ≠ query.treatment) :
    ∃ copy, resolveInput query.plan world x = .inr copy := by
  rw [resolveInput.eq_def]
  split
  · exact ⟨_, rfl⟩
  · rename_i a fixed
    have impossible := query.plan_treatment_only world x
    rw [fixed] at impossible
    exact (untreated impossible).elim
  · rename_i earlier prior _
    exact a_nontreatment_input_resolves_to_copy earlier untreated
termination_by world.val
decreasing_by assumption

private theorem raw_walk_uses_treatment_deleted_arcs {possible : V → V → Prop} {left right : Copy query.plan}
    (path : Walk (rawEdge possible) left right) :
    ReachWithin possible (· ≠ query.treatment) left.1 right.1 := by
  induction path with
  | refl => exact ReachWithin.refl (copy_is_not_treatment query _)
  | tail _ edge ih => exact ih.tail edge.1 (copy_is_not_treatment query _)

theorem retained_name_iff_treatment_deleted_reachability
    (blocks : Blocks query.plan B) (possible : V → V → Prop)
    (stable : StableSignatures blocks possible) (x : V) :
    (∃ copy : Available query.plan x, RetainedCopy query blocks possible ⟨x, copy⟩) ↔
      ReachWithin possible (· ≠ query.treatment) x query.outcome := by
  constructor
  · rintro ⟨copy, kept⟩
    obtain ⟨trace, same, raw⟩ :=
      (quotient_retained_iff_raw_retained blocks possible stable (queriedCopy query) (commonBlock blocks ⟨x, copy⟩)).mp kept
    have sameName : trace.1 = x := congrArg Sigma.fst same
    rw [← sameName]
    exact raw_walk_uses_treatment_deleted_arcs query raw
  · rintro ⟨first, route⟩
    let present (v : V) := ∃ copy : Available query.plan v, RetainedCopy query blocks possible ⟨v, copy⟩
    have extend {s t : V} (start : s ≠ query.treatment)
        (walk : Walk (fun p q => possible p q ∧ q ≠ query.treatment) s t) :
        present t → present s := by
      induction walk with
      | refl => exact id
      | @tail p t previous edge ih =>
        rintro ⟨target, retained⟩
        have untreated : p ≠ query.treatment := (show ReachWithin possible (· ≠ query.treatment) s p
          from ⟨start, previous⟩).target
        obtain ⟨provider, actual⟩ := a_nontreatment_input_resolves_to_copy query target.val untreated
        have raw : rawEdge possible ⟨p, provider⟩ ⟨t, target⟩ := ⟨edge.1, actual⟩
        have lifted : quotientEdge blocks possible (commonBlock blocks ⟨p, provider⟩) (commonBlock blocks ⟨t, target⟩) :=
          ⟨_, _, raw, rfl, rfl⟩
        exact ih ⟨provider, Walk.trans (.tail (.refl _) lifted) retained⟩
    exact extend first route ⟨(queriedCopy query).2, .refl _⟩

theorem retained_set_is_treatment_deleted_ancestry
    (blocks : Blocks query.plan B) (possible : V → V → Prop)
    (stable : StableSignatures blocks possible) (retained : Finset V)
    (representatives : RetainedRepresentatives query blocks possible retained) (x : V) :
    x ∈ retained ↔ ReachWithin possible (· ≠ query.treatment) x query.outcome :=
  (representatives.retained_iff x).trans (retained_name_iff_treatment_deleted_reachability query blocks possible stable x)

#print axioms retained_set_is_treatment_deleted_ancestry

end CtfLean.PAGParallelExactPossibleSupport
