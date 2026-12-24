import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSinks

/-! Finite Boolean reachability by removing newly reached vertices from
the list of vertices still to be visited. -/

namespace CtfLean.ExecutableGraphReachability

open IntrinsicSinks

variable {V : Type} [DecidableEq V]

private def advance (vertices : List V) (edge : V → V → Bool) (unseen : List V) : List V :=
  unseen.filter fun y => !(vertices.any fun x => decide (x ∉ unseen) && edge x y)

private theorem advance_members (vertices : List V) (edge : V → V → Bool) (unseen : List V) (y : V) :
    y ∈ advance vertices edge unseen ↔
      y ∈ unseen ∧ ¬ ∃ x, x ∈ vertices ∧ x ∉ unseen ∧ edge x y = true := by
  simp [advance]

private theorem advance_shortens (vertices : List V) (edge : V → V → Bool) (unseen : List V)
    (changed : advance vertices edge unseen ≠ unseen) :
    (advance vertices edge unseen).length < unseen.length := by
  have subset : (advance vertices edge unseen).Sublist unseen := List.filter_sublist
  exact Nat.lt_of_le_of_ne subset.length_le (fun equal => changed (subset.eq_of_length equal))

private def settle (vertices : List V) (edge : V → V → Bool) (unseen : List V) : List V :=
  if _h : advance vertices edge unseen = unseen then unseen else settle vertices edge (advance vertices edge unseen)
termination_by unseen.length
decreasing_by exact advance_shortens vertices edge unseen _h

private theorem settle_spec (vertices : List V) (edge : V → V → Bool) (unseen : List V) (source : V)
    (earlier : ∀ v, v ∉ unseen → Walk (fun x y => edge x y = true) source v) :
    let final := settle vertices edge unseen
    advance vertices edge final = final ∧ final.Sublist unseen ∧
      ∀ v, v ∉ final → Walk (fun x y => edge x y = true) source v := by
  rw [settle]
  split
  · rename_i stable
    exact ⟨stable, List.Sublist.refl _, earlier⟩
  · rename_i changed
    have growsSoundly (v : V) (removed : v ∉ advance vertices edge unseen) :
        Walk (fun x y => edge x y = true) source v := by
      by_cases known : v ∈ unseen
      · have newReach : ∃ x, x ∈ vertices ∧ x ∉ unseen ∧ edge x v = true :=
          Classical.byContradiction fun none => removed ((advance_members _ _ _ _).mpr ⟨known, none⟩)
        obtain ⟨parent, _, reached, adjacent⟩ := newReach
        exact .tail (earlier parent reached) adjacent
      · exact earlier v known
    obtain ⟨stable, inside, sound⟩ := settle_spec vertices edge (advance vertices edge unseen) source growsSoundly
    exact ⟨stable, inside.trans List.filter_sublist, sound⟩
termination_by unseen.length
decreasing_by exact advance_shortens vertices edge unseen ‹advance vertices edge unseen ≠ unseen›

/-- Compute reflexive directed reachability from a fixed source. -/
def reachable (vertices : List V) (edge : V → V → Bool) (source target : V) : Bool :=
  let initial := vertices.filter fun x => decide (x ≠ source)
  decide (target ∉ settle vertices edge initial)

theorem reachable_eq_true_iff (vertices : List V) (covers : ∀ v, v ∈ vertices)
    (edge : V → V → Bool) (source target : V) :
    reachable vertices edge source target = true ↔ Walk (fun x y => edge x y = true) source target := by
  let initial := vertices.filter fun x => decide (x ≠ source)
  let final := settle vertices edge initial
  have sourceAbsent : source ∉ initial := by simp [initial]
  have initialSound (v : V) (known : v ∉ initial) : Walk (fun x y => edge x y = true) source v := by
    have equal : v = source := Classical.byContradiction fun different =>
      known (List.mem_filter.mpr ⟨covers v, decide_eq_true different⟩)
    subst v
    exact .refl source
  obtain ⟨stable, inside, sound⟩ := settle_spec vertices edge initial source initialSound
  have closed (x y : V) (present : x ∉ final) (link : edge x y = true) : y ∉ final := by
    intro included
    have stays : y ∈ advance vertices edge final := stable.symm ▸ included
    exact (advance_members _ _ _ _).mp stays |>.2 ⟨x, covers x, present, link⟩
  change decide (target ∉ final) = true ↔ _
  rw [decide_eq_true_eq]
  refine ⟨sound target, ?_⟩
  intro walk
  induction walk with
  | refl => exact fun member => sourceAbsent (inside.subset member)
  | tail visited adjacent earlier => exact closed _ _ earlier adjacent

/-- Full scan charges count all pairs that a pass could test before
short-circuiting. Vertex equality and adjacency-query costs are separate. -/
structure ReachCost where
  passes : Nat
  candidatePairs : Nat

private def settleCost (vertices : List V) (edge : V → V → Bool) (unseen : List V) : ReachCost :=
  let candidates := vertices.length * unseen.length
  if _fixed : advance vertices edge unseen = unseen then ⟨1, candidates⟩
  else
    let spent := settleCost vertices edge (advance vertices edge unseen)
    ⟨spent.passes + 1, spent.candidatePairs + candidates⟩
termination_by unseen.length
decreasing_by exact advance_shortens vertices edge unseen _fixed

private theorem settleCost_bounds (vertices : List V) (edge : V → V → Bool) (unseen : List V) :
    (settleCost vertices edge unseen).passes ≤ unseen.length + 1 ∧
      (settleCost vertices edge unseen).candidatePairs ≤
        (settleCost vertices edge unseen).passes * (vertices.length * unseen.length) := by
  rw [settleCost]
  split
  · exact ⟨Nat.succ_le_succ (Nat.zero_le _), by simp⟩
  · rename_i changed
    let next := advance vertices edge unseen
    have shorter : next.length < unseen.length := advance_shortens vertices edge unseen changed
    have old := settleCost_bounds vertices edge next
    refine ⟨Nat.succ_le_succ (Nat.le_trans old.1 shorter), ?_⟩
    have budget := Nat.le_trans old.2
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left vertices.length (Nat.le_of_lt shorter)))
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_right budget _
termination_by unseen.length
decreasing_by exact advance_shortens vertices edge unseen ‹advance vertices edge unseen ≠ unseen›

/-- Count saturation passes and candidate edge pairs for the same search
performed by `reachable`. This cost counts full scans regardless of early exit. -/
def reachableCost (vertices : List V) (edge : V → V → Bool) (source : V) : ReachCost :=
  settleCost vertices edge (vertices.filter fun x => decide (x ≠ source))

theorem reachableCost_bounds (vertices : List V) (edge : V → V → Bool) (source : V) :
    (reachableCost vertices edge source).passes ≤ vertices.length + 1 ∧
      (reachableCost vertices edge source).candidatePairs ≤
        (vertices.length + 1) * (vertices.length * vertices.length) := by
  let initial := vertices.filter fun x => decide (x ≠ source)
  have shorter : initial.length ≤ vertices.length := List.length_filter_le _ _
  have bound := settleCost_bounds vertices edge initial
  have passes := Nat.le_trans bound.1 (Nat.succ_le_succ shorter)
  exact ⟨passes, Nat.le_trans bound.2 (Nat.mul_le_mul passes (Nat.mul_le_mul_left _ shorter))⟩

#print axioms reachableCost_bounds

#print axioms reachable_eq_true_iff

end CtfLean.ExecutableGraphReachability
