import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MinimalActiveSplices

/-! Lexicographic minimization of m-connecting paths by length and then
collider distance to conditioning (Ali–Richardson–Spirtes 2009, §3.9). -/

namespace CtfLean.ClosestActivePaths

open BowDownward MSeparation ShortestDirectedRoutes MinimalActiveSplices

variable {V : Type} {g : Diagram V} {condition : V → Prop}

noncomputable def activationDistance (g : Diagram V) (condition : V → Prop) (x : V) : Nat := by
  classical
  exact if supported : AncestorOfCondition g condition x then
    (Classical.choose (shortest_directed_route_exists condition supported)).length
  else 0

theorem activationDistance_eq_of_shortest {x target : V} {after : List V}
    (short : ShortestTo g condition x after target) :
    activationDistance g condition x = after.length := by
  classical
  have supported : AncestorOfCondition g condition x := ⟨target, short.target, short.route.ancestor⟩
  unfold activationDistance
  rw [dite_eq_left supported]
  obtain ⟨last, least⟩ := Classical.choose_spec (shortest_directed_route_exists condition supported)
  exact Nat.le_antisymm (least.minimum _ target short.route short.target)
    (short.minimum _ last least.route least.target)

theorem activationDistance_zero_of_conditioned {x : V} (selected : condition x) :
    activationDistance g condition x = 0 :=
  activationDistance_eq_of_shortest ⟨.here x, selected, fun _ _ _ _ => Nat.zero_le _⟩

theorem activationDistance_next {x y target : V} {rest : List V}
    (short : ShortestTo g condition x (y :: rest) target) :
    activationDistance g condition x = activationDistance g condition y + 1 := by
  cases short.route with
  | step direct suffix =>
    have shorter : ShortestTo g condition y rest target := by
      refine ⟨suffix, short.target, ?_⟩
      intro other last route inCondition
      exact Nat.le_of_succ_le_succ (short.minimum (y :: other) last (.step direct route) inCondition)
    rw [activationDistance_eq_of_shortest short, activationDistance_eq_of_shortest shorter]
    rfl

/-- An active route together with the sum of conditioning distances over
its collider occurrences. The marked route and the score are built together. -/
inductive ScoredActive (g : Diagram V) (condition : V → Prop) :
    V → Bool → V → Bool → List V → Nat → Prop
  | direct : markedEdge g x i y j → ScoredActive g condition x i y j [] 0
  | prepend : markedEdge g x i y incoming → ActiveAt g condition y incoming outgoing →
      ScoredActive g condition y outgoing z j rest cost →
      ScoredActive g condition x i z j (y :: rest)
        ((if incoming && outgoing then activationDistance g condition y else 0) + cost)

theorem ScoredActive.active {s t : V} {i j : Bool} {inside : List V} {cost : Nat}
    (path : ScoredActive g condition s i t j inside cost) :
    MixedWalk g (ActiveAt g condition) s i t j inside := by
  induction path with
  | direct e => exact .edge e
  | prepend e turn _ ih => exact .prepend e turn ih

theorem active_path_has_score {s t : V} {i j : Bool} {inside : List V}
    (path : MixedWalk g (ActiveAt g condition) s i t j inside) :
    ∃ cost, ScoredActive g condition s i t j inside cost := by
  induction path with
  | edge e => exact ⟨0, .direct e⟩
  | prepend e turn _ ih =>
    obtain ⟨cost, suffix⟩ := ih
    exact ⟨_, .prepend e turn suffix⟩

structure ClosestActive (g : Diagram V) (condition : V → Prop)
    (s : V) (i : Bool) (t : V) (j : Bool) (inside : List V) (cost : Nat) : Prop where
  path : ScoredActive g condition s i t j inside cost
  simple : (s :: (inside ++ [t])).Nodup
  least : ∀ i' j' (inside' : List V) cost',
    ScoredActive g condition s i' t j' inside' cost' → (s :: (inside' ++ [t])).Nodup →
    inside.length ≤ inside'.length ∧ (inside.length = inside'.length → cost ≤ cost')

theorem closest_active_exists {s t : V} (connects : MConnected g condition s t) :
    ∃ i j inside cost, ClosestActive g condition s i t j inside cost := by
  let possibleLength (n : Nat) := ∃ (i j : Bool) (inside : List V) (cost : Nat),
    ScoredActive g condition s i t j inside cost ∧
      (s :: (inside ++ [t])).Nodup ∧ inside.length = n
  obtain ⟨i, j, inside, active, simple⟩ := connects
  obtain ⟨cost, scored⟩ := active_path_has_score active
  have someLength : ∃ n, possibleLength n := ⟨inside.length, i, j, inside, cost, scored, simple, rfl⟩
  obtain ⟨n, ⟨i, j, inside, cost, scored, simple, size⟩, shortest⟩ := nat_minimum someLength
  let possibleCost (cost : Nat) := ∃ (i j : Bool) (inside : List V),
    ScoredActive g condition s i t j inside cost ∧
      (s :: (inside ++ [t])).Nodup ∧ inside.length = n
  have someCost : ∃ cost, possibleCost cost := ⟨cost, i, j, inside, scored, simple, size⟩
  obtain ⟨lowCost, ⟨i, j, chosen, scored, simple, size⟩, cheapest⟩ := nat_minimum someCost
  refine ⟨i, j, chosen, lowCost, ⟨scored, simple, ?_⟩⟩
  intro i' j' inside' cost' connected distinct
  refine ⟨?_, ?_⟩
  · rw [size]
    exact shortest inside'.length ⟨i', j', inside', cost', connected, distinct, rfl⟩
  · intro tied
    exact cheapest cost' ⟨i', j', inside', connected, distinct, tied.symm.trans size⟩

theorem ClosestActive.minimal {s t : V} {i j : Bool} {inside : List V} {cost : Nat}
    (closest : ClosestActive g condition s i t j inside cost) :
    MinimalActive g condition s t inside := by
  refine ⟨closest.simple, ⟨i, j, closest.path.active⟩, ?_⟩
  intro smaller i' j' sublist shorter active
  obtain ⟨cost', scored⟩ := active_path_has_score active
  have simple := ((sublist.append (List.Sublist.refl [t])).cons_cons s).nodup closest.simple
  have above := (closest.least i' j' smaller cost' scored simple).1
  omega

#print axioms activationDistance_next
#print axioms closest_active_exists
#print axioms ClosestActive.minimal

end CtfLean.ClosestActivePaths
