import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MinimalDiscrimination

/-! The interval order in Ali–Richardson–Spirtes (2009), Lemma 3.15.
Indices give positions in a fixed simple path. -/

namespace CtfLean.DiscriminatingIntervalOrder

open ShortestDirectedRoutes

def StrictlyBetween (left center right : Nat) : Prop :=
  (left < center ∧ center < right) ∨ (right < center ∧ center < left)

def Dependency (eligible : Nat → Prop) (source : Nat → Nat) (a b : Nat) : Prop :=
  eligible a ∧ eligible b ∧ StrictlyBetween (source b) a b

private theorem nat_maximum (accepts : Nat → Prop) (existsValue : ∃ n, accepts n)
    (limit : Nat) (bounded : ∀ n, accepts n → n ≤ limit) :
    ∃ n, accepts n ∧ ∀ m, accepts m → m ≤ n := by
  classical
  induction limit with
  | zero =>
    obtain ⟨n, accepted⟩ := existsValue
    have zeroAt : n = 0 := Nat.eq_zero_of_le_zero (bounded n accepted)
    subst n
    exact ⟨0, accepted, bounded⟩
  | succ limit ih =>
    by_cases reached : accepts (limit + 1)
    · exact ⟨limit + 1, reached, bounded⟩
    · apply ih
      intro n accepted
      have nBound := bounded n accepted
      have smaller : n ≠ limit + 1 := fun same => reached (same ▸ accepted)
      omega

/-- On a bounded set of centers, if every center has a dependency, then
there is an opposite pair of dependencies. The proof takes the rightmost
center pointing to the right, then the nearest of its own dependencies. -/
theorem opposite_interval_dependencies (active : Nat → Prop) (source : Nat → Nat)
    (limit : Nat) (bounded : ∀ b, active b → b ≤ limit)
    (hasCenter : ∃ b, active b) (different : ∀ b, active b → source b ≠ b)
    (hasDependency : ∀ b, active b → ∃ a, active a ∧ StrictlyBetween (source b) a b) :
    ∃ a b, active a ∧ active b ∧ StrictlyBetween (source b) a b ∧
      StrictlyBetween (source a) b a := by
  classical
  obtain ⟨first, firstActive, minimum⟩ := nat_minimum hasCenter
  obtain ⟨earlier, earlierActive, betweenFirst⟩ := hasDependency first firstActive
  have pointsRight : ∃ b, active b ∧ b < source b := by
    rcases betweenFirst with ⟨_, earlierThanFirst⟩ | ⟨less, more⟩
    · exact (Nat.not_lt_of_ge (minimum earlier earlierActive) earlierThanFirst).elim
    · exact ⟨first, firstActive, Nat.lt_trans less more⟩
  obtain ⟨leftCenter, ⟨leftActive, pointsRight⟩, rightmost⟩ :=
    nat_maximum (fun b => active b ∧ b < source b) pointsRight limit
      (fun b accepted => bounded b accepted.1)
  have hasInside : ∃ a, active a ∧ leftCenter < a ∧ a < source leftCenter := by
    obtain ⟨a, accepted, between⟩ := hasDependency leftCenter leftActive
    rcases between with ⟨one, two⟩ | inside
    · omega
    · exact ⟨a, accepted, inside⟩
  obtain ⟨rightCenter, ⟨rightActive, leftBeforeRight, rightBeforeSource⟩, nearest⟩ :=
    nat_minimum hasInside
  have pointsLeft : source rightCenter < rightCenter := by
    have notRightwards : ¬ rightCenter < source rightCenter := fun rightwards =>
      Nat.not_le_of_gt leftBeforeRight (rightmost rightCenter ⟨rightActive, rightwards⟩)
    have distinct := different rightCenter rightActive
    omega
  obtain ⟨k, kActive, insideRight⟩ := hasDependency rightCenter rightActive
  have within : source rightCenter < k ∧ k < rightCenter := by
    rcases insideRight with left | ⟨one, two⟩
    · exact left
    · omega
  have canBeLeft : k ≤ leftCenter := by
    apply Nat.le_of_not_gt
    intro closer
    have sameGroup := nearest k ⟨kActive, closer, Nat.lt_trans within.2 rightBeforeSource⟩
    omega
  exact ⟨leftCenter, rightCenter, leftActive, rightActive,
    .inl ⟨Nat.lt_of_lt_of_le within.1 canBeLeft, leftBeforeRight⟩,
    .inr ⟨leftBeforeRight, rightBeforeSource⟩⟩

theorem dependency_well_founded (eligible : Nat → Prop) (source : Nat → Nat) (limit : Nat)
    (bounded : ∀ b, eligible b → b ≤ limit)
    (endpointsDiffer : ∀ b, eligible b → source b ≠ b)
    (noOpposite : ∀ a b, Dependency eligible source a b → ¬ Dependency eligible source b a) :
    WellFounded (Dependency eligible source) := by
  classical
  constructor
  intro x
  apply Classical.byContradiction
  intro inaccessible
  let bad (v : Nat) := eligible v ∧ ¬ Acc (Dependency eligible source) v
  have eligibleX : eligible x := by
    apply Classical.byContradiction
    intro notIn
    exact inaccessible (.intro x (fun v link => (notIn link.2.1).elim))
  have each (b : Nat) (badB : bad b) : ∃ a, bad a ∧ StrictlyBetween (source b) a b := by
    apply Classical.byContradiction
    intro cannot
    apply badB.2
    refine .intro b ?_
    intro a link
    apply Classical.byContradiction
    intro alsoBad
    exact cannot ⟨a, ⟨link.1, alsoBad⟩, link.2.2⟩
  obtain ⟨a, b, badA, badB, withinA, withinB⟩ := opposite_interval_dependencies bad source limit
    (fun b accepted => bounded b accepted.1) ⟨x, eligibleX, inaccessible⟩
    (fun b accepted => endpointsDiffer b accepted.1) each
  exact noOpposite a b ⟨badA.1, badB.1, withinA⟩ ⟨badB.1, badA.1, withinB⟩

#print axioms opposite_interval_dependencies
#print axioms dependency_well_founded

end CtfLean.DiscriminatingIntervalOrder
