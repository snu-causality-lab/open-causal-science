import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelTwoEndpointShortening
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcConflict
import Batteries.Tactic.OpenPrivate

/-! A selected collider path witnesses the disagreement in one
compatible district. The endpoints can be two inputs, or one input
and its variable's own output. At most one invisible edge is bowed. -/
namespace CtfLean.PAGUnnestedConflictPath

open BowDownward LatentProjection IntrinsicSinks
open LEGResponseRepresentation MaximalProjectionCompletion PAGCoverMembers
open PAGParallelPcActualPath PAGParallelSelectedPcSource PAGParallelPcConflict
open PAGParallelTwoEndpointShortening InvisibleMAGBow InvisibleMAGBowCompatibility
open private internal_spouse_chain symmetric_original_is_compatible from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelPcConflict
open private keeps_spouse_path from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelTwoEndpointShortening

variable {V Level : Type} {mag : Diagram V}

abbrev ReadsCoordinate (mag : Diagram V) (p x : V) : Prop := x = p ∨ mag.directed p x

private theorem both_directed_right_or_first_bow (valid : BaseMAG mag)
    (active : V → Prop) (level : V → Level) {p l first last r : V}
    (activeL : active l) (activeFirst : active first) (activeLast : active last) (activeR : active r)
    (leftInput : mag.directed p l) (rightReads : ReadsCoordinate mag p r)
    (leftArrow : InvisibleDirectedEdge mag l first) (rightArrow : InvisibleDirectedEdge mag r last)
    (spouses : Walk (ActiveSpouses mag active) first last) (different : level l ≠ level r) :
    ∃ (a b : V) (actual : Diagram V),
      CompatibleWith mag actual ∧ actual.directed = mag.directed ∧ ReadsCoordinate mag p a ∧ ReadsCoordinate mag p b ∧
      active a ∧ active b ∧ level a ≠ level b ∧ Walk (ActiveSpouses actual active) a b := by
  have apart : p ≠ first := by
    intro same
    subst first
    exact valid.acyclic p l leftInput (.tail (.refl _) leftArrow.1)
  have nextInput := treatment_is_parent_of_first_inner_vertex valid apart leftInput leftArrow
  classical
  by_cases clash : level l = level first
  · have add := invisible_arrow_has_compatible_bow valid rightArrow
    have keep := keeps_spouse_path mag active r last spouses
    exact ⟨first,r,bowedDiagram mag r last,add.1,rfl,.inr nextInput,rightReads,activeFirst,activeR,
      fun same => different (clash.trans same),.tail keep ⟨activeLast,activeR,.inr add.2.2⟩⟩
  · have add := invisible_arrow_has_compatible_bow valid leftArrow
    exact ⟨l,first,bowedDiagram mag l first,add.1,rfl,.inr leftInput,.inr nextInput,activeL,activeFirst,clash,
      .tail (.refl _) ⟨activeL,activeFirst,.inl add.2.2⟩⟩

private theorem base_spouses_in_symmetric (active : V → Prop) {s t : V}
    (path : Walk (ActiveSpouses mag active) s t) :
    Walk (ActiveSpouses (symmetricDiagram mag) active) s t := by
  apply path.lift
  intro p x h
  exact ⟨h.1,h.2.1,.inl h.2.2⟩

theorem actual_conflicting_pc_path_has_one_compatible_district (valid : BaseMAG mag)
    (active : V → Prop) (level : V → Level) {p s t : V} {middle : List V}
    (left : active s) (right : active t) (leftReads : ReadsCoordinate mag p s) (rightReads : ReadsCoordinate mag p t)
    (different : level s ≠ level t) (path : ActualPcPath mag active s false t false middle) :
    ∃ (a b : V) (actual : Diagram V),
      CompatibleWith mag actual ∧ actual.directed = mag.directed ∧ ReadsCoordinate mag p a ∧ ReadsCoordinate mag p b ∧
      active a ∧ active b ∧ level a ≠ level b ∧ Walk (ActiveSpouses actual active) a b := by
  have fromPure (route : Walk (ActiveSpouses mag active) s t) :
      ∃ (a b : V) (actual : Diagram V),
        CompatibleWith mag actual ∧ actual.directed = mag.directed ∧ ReadsCoordinate mag p a ∧ ReadsCoordinate mag p b ∧
        active a ∧ active b ∧ level a ≠ level b ∧ Walk (ActiveSpouses actual active) a b :=
    ⟨s,t,symmetricDiagram mag,symmetric_original_is_compatible valid,rfl,leftReads,rightReads,left,right,different,
      base_spouses_in_symmetric active route⟩
  have withBow {u v : V} (arrow : InvisibleDirectedEdge mag u v)
      (route : Walk (ActiveSpouses (bowedDiagram mag u v) active) s t) :
      ∃ (a b : V) (actual : Diagram V),
        CompatibleWith mag actual ∧ actual.directed = mag.directed ∧ ReadsCoordinate mag p a ∧ ReadsCoordinate mag p b ∧
        active a ∧ active b ∧ level a ≠ level b ∧ Walk (ActiveSpouses actual active) a b :=
    ⟨s,t,bowedDiagram mag u v,(invisible_arrow_has_compatible_bow valid arrow).1,rfl,leftReads,rightReads,
      left,right,different,route⟩
  cases path with
  | single edge =>
    rcases edge with spouses | ⟨_,arrow⟩ | ⟨_,arrow⟩
    · exact fromPure (.tail (.refl _) ⟨left,right,spouses⟩)
    · exact withBow arrow (.tail (.refl _) ⟨left,right,.inl (invisible_arrow_has_compatible_bow valid arrow).2.2⟩)
    · exact withBow arrow (.tail (.refl _) ⟨left,right,.inr (invisible_arrow_has_compatible_bow valid arrow).2.2⟩)
  | @prepend _ _ first _ _ _ edge onFirst later =>
    obtain ⟨last,onLast,chain,ending⟩ := internal_spouse_chain later onFirst rfl rfl
    rcases edge with arrival | ⟨_,leave⟩ | ⟨impossible,_⟩
    · have begun := (Walk.tail (.refl _) ⟨left,onFirst,arrival⟩).trans chain
      rcases ending with intoT | fromT
      · exact fromPure (.tail begun ⟨onLast,right,intoT⟩)
      · exact withBow fromT (.tail (keeps_spouse_path mag active t last begun)
          ⟨onLast,right,.inr (invisible_arrow_has_compatible_bow valid fromT).2.2⟩)
    · rcases ending with intoT | fromT
      · exact withBow leave
          ((Walk.tail (.refl _) ⟨left,onFirst,.inl (invisible_arrow_has_compatible_bow valid leave).2.2⟩).trans
            (keeps_spouse_path mag active s first (.tail chain ⟨onLast,right,intoT⟩)))
      · rcases leftReads with same | leftInput
        · rcases rightReads with same' | rightInput
          · exact (different (congrArg level (same.trans same'.symm))).elim
          · have reversed := chain.reverse (fun {_ _} h =>
                ⟨h.2.1,h.1,h.2.2.elim Or.inr Or.inl⟩)
            exact both_directed_right_or_first_bow valid active level right onLast onFirst left
              rightInput (.inl same) fromT leave reversed different.symm
        · exact both_directed_right_or_first_bow valid active level left onFirst onLast right
            leftInput rightReads leave fromT chain different
    · cases impossible

#print axioms actual_conflicting_pc_path_has_one_compatible_district

end CtfLean.PAGUnnestedConflictPath
