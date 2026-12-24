import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.AridInducingPaths

/-! Use the defining parent and spouse-connectivity rules of maximal
arid projection, and derive their structural properties explicitly. -/

namespace CtfLean.MaximalAridClosureProjection

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open MAGMarkExtension LEGMarkSelection LEGMarkSchedule FiniteProjectionCover LEGRanking
open AridInducingPaths AridCompletionReduction

variable {V : Type} {g h : Diagram V}

private theorem choose_top (finite : Enumerated V) (rank : V → Nat) {P : V → Prop}
    (possibly : ∃ x, P x) : ∃ x, P x ∧ ∀ y, P y → rank y ≤ rank x := by
  classical
  obtain ⟨vs, all⟩ := finite
  have aux (xs : List V) (existsMember : ∃ x, x ∈ xs ∧ P x) :
      ∃ top, top ∈ xs ∧ P top ∧ ∀ x, x ∈ xs → P x → rank x ≤ rank top := by
    induction xs with
    | nil =>
      obtain ⟨_, impossible, _⟩ := existsMember
      exact (List.not_mem_nil impossible).elim
    | cons x rest ih =>
      by_cases tail : ∃ v, v ∈ rest ∧ P v
      · obtain ⟨choice, occurs, good, top⟩ := ih tail
        by_cases headTop : P x ∧ rank choice < rank x
        · refine ⟨x, List.mem_cons_self, headTop.1, ?_⟩
          intro y seen valid
          rcases List.mem_cons.mp seen with rfl | fromRest
          · exact Nat.le_refl _
          · exact Nat.le_trans (top y fromRest valid) (Nat.le_of_lt headTop.2)
        · refine ⟨choice, List.mem_cons_of_mem _ occurs, good, ?_⟩
          intro y seen valid
          rcases List.mem_cons.mp seen with rfl | fromRest
          · exact Nat.le_of_not_gt (fun gt => headTop ⟨valid, gt⟩)
          · exact top y fromRest valid
      · obtain ⟨y, seen, good⟩ := existsMember
        rcases List.mem_cons.mp seen with eq | fromTail
        · subst y
          refine ⟨x, List.mem_cons_self, good, ?_⟩
          intro z present valid
          rcases List.mem_cons.mp present with rfl | fromRest
          · exact Nat.le_refl _
          · exact (tail ⟨z, fromRest, valid⟩).elim
        · exact (tail ⟨y, fromTail, good⟩).elim
  obtain ⟨p, valid⟩ := possibly
  obtain ⟨top, _, situation, maximal⟩ := aux vs ⟨p, all p, valid⟩
  exact ⟨top, situation, fun x => maximal x (all x)⟩

theorem reachable_closure_spouse_connected_to_some_seed
    (finite : Enumerated V) {rank : V → Nat} (ranked : Ranking g rank)
    {seed closure : V → Prop} (closed : ClosedUnderUnfixedDistrict g seed closure)
    {x : V} (inside : closure x) :
    ∃ member, seed member ∧ Ancestor (WithinSpouse g closure) x member := by
  let qualifies (r : V) := closure r ∧ Ancestor (WithinSpouse g closure) x r
  obtain ⟨last, valid, top⟩ := choose_top finite rank
    (show ∃ y, qualifies y from ⟨x, inside, .refl x⟩)
  refine ⟨last, ?_, valid.2⟩
  apply Classical.byContradiction
  intro notSeed
  obtain ⟨successor, inClosure, proper, reaches, paired⟩ := closed.nonfixable last valid.1 notSeed
  have before := strict_ancestor_lt ranked reaches proper
  exact Nat.not_le_of_gt before (top successor ⟨inClosure, ancestor_trans valid.2 paired⟩)

private theorem reversed_spouse_route {closure : V → Prop} {x y : V}
    (reaches : Ancestor (WithinSpouse g closure) x y) : Ancestor (WithinSpouse g closure) y x := by
  induction reaches with
  | refl => exact .refl _
  | tail _ edge ih =>
    exact ancestor_trans (.tail (.refl _) ⟨edge.2.1, edge.1, edge.2.2.elim Or.inr Or.inl⟩) ih

private theorem connected_pair_closure_from_endpoints (finite : Enumerated V) {rank : V → Nat}
    (ranked : Ranking g rank) {a b : V} {closure : V → Prop}
    (closed : ClosedUnderUnfixedDistrict g (fun y => y = a ∨ y = b) closure)
    (endpoints : Ancestor (WithinSpouse g closure) a b) :
    ∀ x y, closure x → closure y → Ancestor (WithinSpouse g closure) x y := by
  intro x y left right
  obtain ⟨p, pSeed, toP⟩ := reachable_closure_spouse_connected_to_some_seed finite ranked closed left
  obtain ⟨q, qSeed, toQ⟩ := reachable_closure_spouse_connected_to_some_seed finite ranked closed right
  have between : Ancestor (WithinSpouse g closure) p q := by
    rcases pSeed with rfl | rfl <;> rcases qSeed with rfl | rfl
    · exact .refl _
    · exact endpoints
    · exact reversed_spouse_route endpoints
    · exact .refl _
  exact ancestor_trans (ancestor_trans toP between) (reversed_spouse_route toQ)

abbrev ClosureFamily (V : Type) := (V → Prop) → V → Prop

def AridDirected (g : Diagram V) (closure : ClosureFamily V) (a b : V) : Prop :=
  a ≠ b ∧ ∃ x, closure (fun v => v = b) x ∧ g.directed a x

def AridBidirected (g : Diagram V) (closure : ClosureFamily V) (a b : V) : Prop :=
  a ≠ b ∧ ¬ AridDirected g closure a b ∧ ¬ AridDirected g closure b a ∧
    ∀ x y, closure (fun v => v = a ∨ v = b) x → closure (fun v => v = a ∨ v = b) y →
      Ancestor (WithinSpouse g (closure (fun v => v = a ∨ v = b))) x y

/-- Definition 13 in the no-selection setting. The closure of a pair
is required to be bidirected-connected. Parent membership may come
from any member of the singleton closure. -/
def aridProjection (g : Diagram V) (closure : ClosureFamily V) : Diagram V :=
  ⟨AridDirected g closure, AridBidirected g closure⟩

private theorem swapped_seed (a b : V) : (fun x => x = a ∨ x = b) = (fun x => x = b ∨ x = a) :=
  funext fun _ => propext or_comm

theorem definition_arid_describes_edges (closure : ClosureFamily V)
    (reachable : ∀ seed, ClosedUnderUnfixedDistrict g seed (closure seed)) :
    AridEdgeDescription g (aridProjection g closure) closure := by
  refine ⟨reachable, fun _ _ e => e, ?_⟩
  intro x y pair
  have forward (a b : V) (edge : AridBidirected g closure a b) :
      Ancestor (WithinSpouse g (closure (fun v => v = a ∨ v = b))) a b :=
    edge.2.2.2 a b ((reachable _).includes a (.inl rfl)) ((reachable _).includes b (.inr rfl))
  rcases pair with direct | reverse
  · exact ⟨direct.1, forward x y direct⟩
  · refine ⟨Ne.symm reverse.1, ?_⟩
    rw [swapped_seed x y]
    exact reversed_spouse_route (forward y x reverse)

theorem definition_arid_has_structural_properties (finite : Enumerated V) (acyclic : Acyclic g)
    (loopless : ∀ x, ¬ Spouses g x x) (closure : ClosureFamily V)
    (reachable : ∀ seed, ClosedUnderUnfixedDistrict g seed (closure seed)) :
    AridGraphProperties g (aridProjection g closure) := by
  obtain ⟨rank, ranked⟩ := finite_acyclic_has_ranking finite g acyclic
  have keeps {a b : V} (edge : g.directed a b) : AridDirected g closure a b := by
    have diff : a ≠ b := by
      intro equal
      subst b
      exact acyclic edge (.refl _)
    exact ⟨diff, b, (reachable _).includes b rfl, edge⟩
  have aridStep {a b : V} (edge : AridDirected g closure a b) : Ancestor g.directed a b := by
    obtain ⟨_, v, inClosure, isParent⟩ := edge
    obtain ⟨q, atSeed, reaches⟩ := reachable_closure_is_ancestral_to_seed finite ranked (reachable _) inClosure
    have toB : Ancestor g.directed v b := atSeed ▸ reaches
    exact ancestor_trans (.tail (.refl a) isParent) toB
  refine ⟨?_, fun {_ _} => keeps, ?_, ?_⟩
  · intro a b old
    rcases old with first | second | spouses
    · exact .inl (keeps first)
    · exact .inr (.inl (keeps second))
    · classical
      by_cases direct : AridDirected g closure a b
      · exact .inl direct
      by_cases reverse : AridDirected g closure b a
      · exact .inr (.inl reverse)
      have different : a ≠ b := by
        intro equal
        subst b
        exact loopless a spouses
      let pairSeed (v : V) := v = a ∨ v = b
      have paired : Ancestor (WithinSpouse g (closure pairSeed)) a b :=
        .tail (.refl a) ⟨(reachable pairSeed).includes a (.inl rfl), (reachable pairSeed).includes b (.inr rfl), spouses⟩
      have connected := connected_pair_closure_from_endpoints finite ranked (reachable pairSeed) paired
      exact .inr (.inr (.inl ⟨different, direct, reverse, connected⟩))
  · intro a b
    refine ⟨ancestor_mono (fun {_ _} => keeps), ?_⟩
    intro reached
    induction reached with
    | refl => exact .refl _
    | tail _ direct ih => exact ancestor_trans ih (aridStep direct)
  · intro a b direction pair
    exact pair.elim (fun edge => edge.2.1 direction) (fun edge => edge.2.2.1 direction)

theorem defined_arid_projection_matches_contained_MAG
    (finite : Enumerated V) (acyclic : Acyclic g) (loopless : ∀ x, ¬ Spouses g x x)
    (mag : BaseMAG h) (projek : ProjectsTo g h) (contains : Includes h g)
    (closure : ClosureFamily V) (reachable : ∀ seed, ClosedUnderUnfixedDistrict g seed (closure seed)) :
    SameMarkedEdges (aridProjection g closure) h :=
  arid_projection_matches_contained_MAG finite acyclic mag projek contains
    (definition_arid_has_structural_properties finite acyclic loopless closure reachable)
    (definition_arid_describes_edges closure reachable)

#print axioms defined_arid_projection_matches_contained_MAG

end CtfLean.MaximalAridClosureProjection
