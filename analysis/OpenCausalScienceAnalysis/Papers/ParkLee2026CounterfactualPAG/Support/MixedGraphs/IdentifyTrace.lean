import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifyAncestralFixing
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifyRejectedFixedPoint
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

/-! The ancestral-district Identify routine terminates. Its success
and rejection respectively give valid fixings and a fixed-point obstruction. -/

namespace CtfLean.IdentifyTrace

open IntrinsicSinks IdentifyAncestralFixing IdentifyRejectedFixedPoint

variable {V : Type} {G : Graph V}

/-- The bidirected district of a vertex within the current random set. -/
def component (G : Graph V) (current : Vertices V) (root : V) : Vertices V :=
  fun v => current v ∧ Walk (biEdge G current) root v

private theorem district_of_component {R : Vertices V} {root : V} (present : R root) :
    District G R (component G R root) :=
  ⟨root, present, fun _ => Iff.rfl⟩

theorem district_induces_district {R C : Vertices V} (district : District G R C) :
    District G C C := by
  obtain ⟨root, present, members⟩ := district
  have restrict {x : V} (walk : Walk (biEdge G R) root x) (inside : R x) :
      Walk (biEdge G C) root x := by
    induction walk with
    | refl => exact .refl _
    | tail prior edge ih =>
      exact .tail (ih edge.1)
        ⟨(members _).mpr ⟨edge.1, prior⟩, (members _).mpr ⟨inside, .tail prior edge⟩, edge.2.2⟩
  refine ⟨root, (members root).mpr ⟨present, .refl _⟩, fun v => ?_⟩
  constructor
  · intro member
    have ⟨inside, walk⟩ := (members v).mp member
    exact ⟨member, restrict walk inside⟩
  · exact And.left

private theorem target_in_component {R C : Vertices V} {root : V}
    (connected : District G C C) (rootIn : C root) (within : ∀ v, C v → R v) :
    ∀ v, C v → component G R root v := by
  obtain ⟨origin, _, members⟩ := connected
  have back : Walk (biEdge G C) root origin := ((members root).mp rootIn).2.reverse (by
    intro _ _ edge
    exact ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
  intro v present
  refine ⟨within v present, (back.trans ((members v).mp present).2).lift ?_⟩
  intro a b edge
  exact ⟨within a edge.1, within b edge.2.1, edge.2.2⟩

/-- One trace following exactly the manuscript's two terminal cases and
its strict ancestor-then-district reduction. -/
inductive FromDistrict (G : Graph V) (target : Vertices V) (root : V) :
    Vertices V → Bool → Nat → Prop
  | accepts {current} (same : ancestors G current target = target) :
      FromDistrict G target root current true 0
  | rejects {current} (fixed : ancestors G current target = current) (proper : current ≠ target) :
      FromDistrict G target root current false 0
  | descends {current answer n}
      (notTarget : ancestors G current target ≠ target)
      (shrinks : ancestors G current target ≠ current)
      (later : FromDistrict G target root (component G (ancestors G current target) root) answer n) :
      FromDistrict G target root current answer (n + 1)

def Run (G : Graph V) (source target : Vertices V) (answer : Bool) (reductions : Nat) : Prop :=
  ∃ root, target root ∧ FromDistrict G target root (component G source root) answer reductions

private def Outcome (G : Graph V) (target current : Vertices V) : Bool → Prop
  | true => ∃ order, FixSeq G current order target
  | false => ∃ fixed,
      (∀ v, fixed v → current v) ∧
      (∀ v, target v → fixed v) ∧
      District G fixed fixed ∧
      (∃ v, fixed v ∧ ¬ target v) ∧
      ∀ v, fixed v → ¬ target v → ∃ d, target d ∧ Walk (arrow G fixed) v d

private theorem outcome_of_trace {C T : Vertices V} {root : V} {answer : Bool} {n : Nat}
    (rootIn : C root) (connected : District G C C)
    (trace : FromDistrict G C root T answer n)
    (currentConnected : District G T T) (within : ∀ v, C v → T v)
    (rank : V → Nat) (increasing : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (vertices : List V) (all : ∀ v, v ∈ vertices) : Outcome G C T answer := by
  induction trace with
  | accepts same =>
    obtain ⟨fixed, fixes⟩ := exists_fixing_to_ancestors (C := C) rank increasing vertices all
    exact ⟨fixed, same ▸ fixes⟩
  | @rejects T fixed proper =>
    have outside : ∃ v, T v ∧ ¬ C v := by
      by_contra none
      apply proper
      funext v
      exact propext ⟨fun h => Classical.byContradiction fun other => none ⟨v, h, other⟩, within v⟩
    refine ⟨T, fun _ h => h, within, currentConnected, outside, ?_⟩
    intro v hv _
    have h : ancestors G T C v := fixed.symm ▸ hv
    exact h.2
  | @descends T answer n _ _ trace ih =>
    let A := ancestors G T C
    have cinA : ∀ v, C v → A v := target_in_ancestors within
    have district := district_of_component (G := G) (cinA root rootIn)
    have nextIn (v : V) (h : component G A root v) : T v := h.1.1
    have later := ih (district_induces_district district) (target_in_component connected rootIn cinA)
    cases answer
    · obtain ⟨fixed, inside, maintain, conn, other, descend⟩ := later
      exact ⟨fixed, fun v h => nextIn v (inside v h), maintain, conn, other, descend⟩
    · obtain ⟨toTarget, completion⟩ := later
      obtain ⟨toAncestors, prunes⟩ := exists_fixing_to_ancestors (T := T) (C := C) rank increasing vertices all
      obtain ⟨outsideDistrict, restricts⟩ := exists_isolating_sequence district rank increasing vertices all
      exact ⟨_, prunes.append (restricts.append completion)⟩

/-- A trace succeeds exactly when its target is intrinsic. -/
theorem trace_succeeds_iff_intrinsic {source target : Vertices V} {answer : Bool} {reductions : Nat}
    (within : ∀ v, target v → source v) (connected : District G target target)
    (rank : V → Nat) (increasing : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (vertices : List V) (all : ∀ v, v ∈ vertices)
    (trace : Run G source target answer reductions) : answer = true ↔ Intrinsic G source target := by
  obtain ⟨root, rootIn, trace⟩ := trace
  have firstDistrict := district_of_component (G := G) (within root rootIn)
  have outcome := outcome_of_trace rootIn connected trace (district_induces_district firstDistrict)
    (target_in_component connected rootIn within) rank increasing vertices all
  cases answer
  · obtain ⟨fixed, belongs, keeps, componentConnected, outside, descendant⟩ := outcome
    have obstruction := rejecting_fixed_point_not_intrinsic
      (fun v h => (belongs v h).1) keeps componentConnected outside descendant
    exact ⟨(by intro h; contradiction), fun h => (obstruction h).elim⟩
  · obtain ⟨selected, fixes⟩ := outcome
    obtain ⟨before, initial⟩ := exists_isolating_sequence firstDistrict rank increasing vertices all
    exact ⟨fun _ => ⟨before ++ selected, target, initial.append fixes, connected⟩, fun _ => rfl⟩

variable [Fintype V]

private noncomputable def members (P : Vertices V) : Finset V :=
  open Classical in Finset.univ.filter P

private theorem mem_members (P : Vertices V) (v : V) : v ∈ members P ↔ P v := by
  classical
  simp [members]

private theorem smaller {A B : Vertices V} (inside : ∀ v, A v → B v) (strict : A ≠ B) :
    (members A).card < (members B).card := by
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
  · intro v hv
    exact (mem_members B v).mpr (inside v ((mem_members A v).mp hv))
  · intro same
    apply strict
    funext v
    exact propext ((mem_members A v).symm.trans (same.symm ▸ mem_members B v))

private theorem trace_exists_in_district {target : Vertices V} {root : V}
    (rootIn : target root) (connected : District G target target)
    (current : Vertices V) (within : ∀ v, target v → current v) :
    ∃ answer reductions, FromDistrict G target root current answer reductions ∧
      reductions ≤ (members current).card := by
  classical
  by_cases accepts : ancestors G current target = target
  · exact ⟨true, 0, .accepts accepts, Nat.zero_le _⟩
  by_cases rejects : ancestors G current target = current
  · exact ⟨false, 0, .rejects rejects (rejects ▸ accepts), Nat.zero_le _⟩
  let A := ancestors G current target
  let next := component G A root
  have someGap : (members next).card < (members current).card := by
    apply smaller (fun v h => h.1.1)
    intro same
    apply rejects
    funext v
    exact propext ⟨And.left, fun h => ((same.symm ▸ h : next v).1)⟩
  have nextContains : ∀ v, target v → next v :=
    target_in_component connected rootIn (target_in_ancestors (G := G) within)
  obtain ⟨answer, count, trace, bound⟩ := trace_exists_in_district rootIn connected next nextContains
  exact ⟨answer, count + 1, .descends accepts rejects trace, Nat.succ_le_of_lt (bound.trans_lt someGap)⟩
termination_by (members current).card

/-- The trace exists with at most the ambient number of strict reductions. -/
theorem identify_terminates {source target : Vertices V}
    (within : ∀ v, target v → source v) (connected : District G target target) :
    ∃ answer reductions, Run G source target answer reductions ∧ reductions ≤ Fintype.card V := by
  have rootWitness := connected
  obtain ⟨root, rootIn, _⟩ := rootWitness
  have includes := target_in_component connected rootIn within
  obtain ⟨answer, reductions, trace, bound⟩ :=
    trace_exists_in_district rootIn connected (component G source root) includes
  exact ⟨answer, reductions, ⟨root, rootIn, trace⟩, bound.trans (Finset.card_le_univ _)⟩

#print axioms trace_succeeds_iff_intrinsic
#print axioms identify_terminates

end CtfLean.IdentifyTrace
