module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MixedSeparationExecutable

/-! Zhou, Elahi and Kocaoglu (NeurIPS 2025), Definition 4.3 and
Proposition 4.4(1). Conditioning on the shared root indicator preserves
within-arm separation after the regime graph has been cut.
https://proceedings.neurips.cc/paper_files/paper/2025/hash/6ff3e124a89678abb0dd5ffc322f0700-Abstract-Conference.html -/

namespace OpenCausalScience.Papers.ZhouElahiKocaoglu2025.TwinAugmentation

open MixedGraph

@[expose] public section

variable {n : Nat}

/-- Isolation and root properties of one arm in an augmented pair. -/
structure Arm (G H : MixedGraph n) (inside : Fin n → Bool) (f : Fin n) : Prop where
  outside : inside f = false
  root : ∀ v b, G.edge f true v b = false
  boundary : ∀ {u v a b}, inside u = true → G.edge u a v b = true →
    inside v = true ∨ v = f
  restriction : ∀ {u v a b}, H.edge u a v b = true ↔
    inside u = true ∧ inside v = true ∧ G.edge u a v b = true

def conditionOnIndicator (S : Fin n → Bool) (f : Fin n) (v : Fin n) : Bool :=
  S v || (v == f)

private theorem different_from_indicator {G H : MixedGraph n} {inside : Fin n → Bool}
    {f v : Fin n} (arm : Arm G H inside f) (member : inside v = true) : v ≠ f := by
  rintro rfl
  exact Bool.false_ne_true (arm.outside.symm.trans member)

private theorem indicator_has_no_step {G H : MixedGraph n} {inside S : Fin n → Bool}
    {f : Fin n} (arm : Arm G H inside f) {s t : Arrival n} (atRoot : s.1 = f) :
    ¬ G.Step (conditionOnIndicator S f) s t := by
  rintro ⟨outgoing, edge, turn⟩
  cases outgoing with
  | false => simp [openTurn, conditionOnIndicator, atRoot] at turn
  | true =>
    rw [atRoot, arm.root] at edge
    contradiction

private theorem ancestor_stays_in_arm {G H : MixedGraph n} {inside S : Fin n → Bool}
    {f u : Fin n} (arm : Arm G H inside f) (member : inside u = true) :
    G.AncestorOf (conditionOnIndicator S f) u ↔ H.AncestorOf S u := by
  constructor
  · intro ancestor
    induction ancestor with
    | conditioned h =>
      exact .conditioned (by simpa [conditionOnIndicator, different_from_indicator arm member] using h)
    | @parent u v edge _ ih =>
      have child : inside v = true := by
        rcases arm.boundary member edge with insideV | atRoot
        · exact insideV
        · subst v
          have backwards := (G.symmetric u false f true).symm.trans edge
          rw [arm.root] at backwards
          contradiction
      exact .parent (arm.restriction.mpr ⟨member, child, edge⟩) (ih child)
  · intro ancestor
    induction ancestor with
    | conditioned h => exact .conditioned (by simp [conditionOnIndicator, h])
    | parent edge _ ih =>
      have data := arm.restriction.mp edge
      exact .parent data.2.2 (ih data.2.1)

private theorem step_in_arm_iff {G H : MixedGraph n} {inside S : Fin n → Bool}
    {f : Fin n} (arm : Arm G H inside f) {s t : Arrival n}
    (source : inside s.1 = true) (destination : inside t.1 = true) :
    G.Step (conditionOnIndicator S f) s t ↔ H.Step S s t := by
  have turn_iff (b : Bool) :
      G.openTurn (conditionOnIndicator S f) s b ↔ H.openTurn S s b := by
    unfold openTurn
    split
    · exact ancestor_stays_in_arm arm source
    · simp [conditionOnIndicator, different_from_indicator arm source]
  constructor
  · rintro ⟨b, edge, turn⟩
    exact ⟨b, arm.restriction.mpr ⟨source, destination, edge⟩, (turn_iff b).mp turn⟩
  · rintro ⟨b, edge, turn⟩
    exact ⟨b, (arm.restriction.mp edge).2.2, (turn_iff b).mpr turn⟩

/-- The within-arm part of Proposition 4.4(1), expressed for a cut arm
on the shared vertex universe. It allows a walk to reach F as its last
vertex, so the endpoint restriction is required in both directions. -/
theorem within_arm_connection_iff {G H : MixedGraph n} {inside L R S : Fin n → Bool}
    {f : Fin n} (arm : Arm G H inside f)
    (leftInside : ∀ v, L v = true → inside v = true)
    (rightInside : ∀ v, R v = true → inside v = true) :
    G.WalkConnected L R (conditionOnIndicator S f) ↔ H.WalkConnected L R S := by
  constructor
  · rintro ⟨start, finish, initial, route, right⟩
    have stays {t} (moves : Reach (G.Step (conditionOnIndicator S f)) start t) :
        t.1 = f ∨ (inside t.1 = true ∧ ∃ seed, H.Seed L seed ∧ Reach (H.Step S) seed t) := by
      induction moves with
      | refl =>
        obtain ⟨u, a, atLeft, edge⟩ := initial
        rcases arm.boundary (leftInside u atLeft) edge with member | atRoot
        · exact .inr ⟨member, start, ⟨u, a, atLeft,
            arm.restriction.mpr ⟨leftInside u atLeft, member, edge⟩⟩, .refl _⟩
        · exact .inl atRoot
      | extend _ step ih =>
        rcases ih with atRoot | ⟨inPrev, seed, seeded, earlier⟩
        · exact (indicator_has_no_step arm atRoot step).elim
        · obtain ⟨mark, edge, turn⟩ := step
          rcases arm.boundary inPrev edge with inNext | atRoot
          · exact .inr ⟨inNext, seed, seeded, .extend earlier
              ((step_in_arm_iff arm inPrev inNext).mp ⟨mark, edge, turn⟩)⟩
          · exact .inl atRoot
    rcases stays route with atRoot | ⟨_, seed, seeded, path⟩
    · exact (different_from_indicator arm (rightInside _ right) atRoot).elim
    · exact ⟨seed, finish, seeded, path, right⟩
  · rintro ⟨start, finish, initial, path, right⟩
    obtain ⟨u, a, atLeft, edge⟩ := initial
    obtain ⟨_, _, original⟩ := arm.restriction.mp edge
    have lifted {t} (moves : Reach (H.Step S) start t) :
        Reach (G.Step (conditionOnIndicator S f)) start t := by
      induction moves with
      | refl => exact .refl _
      | extend _ step ih =>
        obtain ⟨mark, edge, turn⟩ := step
        have data := arm.restriction.mp edge
        exact .extend ih ((step_in_arm_iff arm data.1 data.2.1).mpr ⟨mark, edge, turn⟩)
    exact ⟨start, finish, ⟨u, a, atLeft, original⟩, lifted path, right⟩

/-- The raw pair graph underlying Figure 1(c), with F numbered 0,
domain do(X) numbered 1,2,3 and domain do(Z) numbered 4,5,6. -/
def figureOnePair : MixedGraph 7 :=
  ofArcs [(1, 2), (2, 3), (4, 5), (0, 1), (0, 3), (0, 4), (0, 6)] [(2, 3)]

theorem figure_one_pair_orientation_and_separation :
    figureOnePair.edge 2 true 3 true = true ∧
    figureOnePair.edge 5 true 6 true = false ∧
    figureOnePair.mSeparated (· == 2) (· == 3) (vertices [0, 1]) = false ∧
    figureOnePair.mSeparated (· == 4) (· == 5) (vertices [0, 6]) = false ∧
    figureOnePair.mSeparated (· == 1) (· == 4) (fun _ => false) = false ∧
    figureOnePair.mSeparated (· == 1) (· == 4) (· == 0) = true := by
  repeat first | apply And.intro | cbv

end
end OpenCausalScience.Papers.ZhouElahiKocaoglu2025.TwinAugmentation
