import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvariantUnshieldedColliders

/-! Common discriminating paths determine the center's collider status
from separating sets (Ali–Richardson–Spirtes 2009, Lemma 3.9).
Together with the finite-order induction this fixes every ordered
collider head throughout a Markov equivalence class. -/

namespace CtfLean.InvariantOrderedColliders

open BowDownward LatentProjection MSeparation MActiveWalks
open LEGMarkSelection LEGMarkSchedule LEGMarkEquivalence DiscriminatingPathTransfer OrderedMAGTriples
open ScoredActiveSplices LoyalMAGCompletion InvariantUnshieldedColliders ClosestPathActivation

variable {V : Type} {g h : Diagram V} {Z : V → Prop}

private theorem open_collider {x : V} (conditioned : Z x) : ActiveAt g Z x true true :=
  ⟨fun _ => ⟨x, conditioned, .refl x⟩, fun impossible => (impossible ⟨rfl, rfl⟩).elim⟩

private theorem first_parent_outside_condition {s c t : V} {i j : Bool} {inside : List V}
    (path : MixedWalk g (ParentCollider g t) s i c j inside)
    (outside : ∃ x, x ∈ inside ∧ ¬ Z x) :
    ∃ x prior, MixedWalk g (ActiveAt g Z) s i x true prior ∧ g.directed x t ∧ ¬ Z x := by
  classical
  induction path with
  | edge _ =>
    obtain ⟨_, impossible, _⟩ := outside
    exact (List.not_mem_nil impossible).elim
  | @prepend s x c i enter leave j rest edge turn suffix ih =>
    obtain ⟨rfl, rfl, arrows⟩ := turn
    by_cases inZ : Z x
    · have laterOutside : ∃ y, y ∈ rest ∧ ¬ Z y := by
        obtain ⟨y, member, notZ⟩ := outside
        rcases List.mem_cons.mp member with rfl | later
        · exact (notZ inZ).elim
        · exact ⟨y, later, notZ⟩
      obtain ⟨y, prior, fromX, towards, out⟩ := ih laterOutside
      exact ⟨y, x :: prior, .prepend edge (open_collider inZ) fromX, towards, out⟩
    · exact ⟨x, [], .edge edge, arrows, inZ⟩

private theorem separating_set_contains_parents {s c t : V} {i j : Bool} {inside : List V}
    (path : MixedWalk g (ParentCollider g t) s i c j inside)
    (blocks : ¬ ActiveWalk g Z s t) :
    ∀ x ∈ inside, Z x := by
  intro x member
  apply Classical.byContradiction
  intro notZ
  obtain ⟨y, initial, before, directed, outside⟩ :=
    first_parent_outside_condition (Z := Z) path ⟨x, member, notZ⟩
  have turn : ActiveAt g Z y true false :=
    ⟨fun impossible => Bool.noConfusion impossible.2, fun _ => outside⟩
  have endEdge : markedEdge g y false t true := .inl ⟨rfl, rfl, directed⟩
  exact blocks ⟨i, true, initial ++ [y], before.join turn (.edge endEdge)⟩

private theorem exact_arrival {x y : V} {i j : Bool}
    (mag : BaseMAG g) (edge : markedEdge g x i y j) : j = true ↔ HeadInto g x y := by
  rcases edge with ⟨rfl, rfl, directed⟩ | ⟨rfl, rfl, backward⟩ | ⟨rfl, rfl, spouses⟩
  · exact ⟨fun _ => .inl directed, fun _ => rfl⟩
  · exact ⟨fun impossible => Bool.noConfusion impossible, fun clash => False.elim (by
      rcases clash with opposing | spouse
      · exact mag.acyclic y x backward (.tail (.refl x) opposing)
      · exact (mag.ancestral x y spouse).2 (.tail (.refl y) backward))⟩
  · exact ⟨fun _ => .inr spouses, fun _ => rfl⟩

private theorem exact_final_arrival (mag : BaseMAG g) {s p c t : V} {i j : Bool} {prior : List V}
    (route : MixedWalk g (ParentCollider g t) s i c j (prior ++ [p])) :
    j = true ↔ HeadInto g p c := by
  induction prior generalizing s i with
  | nil =>
    cases route with
    | prepend _ _ last =>
      cases last with
      | edge e => exact exact_arrival mag e
  | cons _ _ ih =>
    cases route with
    | prepend _ _ rest => exact ih rest

private theorem markable {c t : V} (adj : GraphAdj g c t) :
    ∃ i j, markedEdge g c i t j := by
  rcases adj with forward | backwards | twins
  · exact ⟨false, true, .inl ⟨rfl, rfl, forward⟩⟩
  · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, backwards⟩)⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, twins⟩)⟩

theorem status_determined_by_separator (mag : BaseMAG g)
    {s p c t : V} {prior : List V} (path : Discriminates g s p c t prior)
    (blocks : ¬ ActiveWalk g Z s t) : TripleCollider g p c t ↔ ¬ Z c := by
  classical
  obtain ⟨i, entering, route⟩ := path.route
  obtain ⟨leaving, j, final⟩ := markable path.final
  have parents := separating_set_contains_parents route blocks
  have initial : MixedWalk g (ActiveAt g Z) s i c entering (prior ++ [p]) := by
    apply route.mapInterior
    intro x member a b label
    obtain ⟨rfl, rfl, _⟩ := label
    exact open_collider (parents x member)
  have exactStatus : (entering = true ∧ leaving = true) ↔ TripleCollider g p c t :=
    and_congr (exact_final_arrival mag route) (exact_arrival mag (flip_marked_edge final))
  constructor
  · intro collider included
    obtain ⟨rfl, rfl⟩ := exactStatus.mpr collider
    exact blocks ⟨i, j, _, initial.join (open_collider included) (.edge final)⟩
  · intro outside
    apply Classical.byContradiction
    intro notCollider
    have turn : ActiveAt g Z c entering leaving :=
      ⟨fun both => (notCollider (exactStatus.mp both)).elim, fun _ => outside⟩
    exact blocks ⟨i, j, _, initial.join turn (.edge final)⟩

theorem equivalent_MAGs_agree_on_discriminated (old : BaseMAG g) (new : BaseMAG h)
    (sameClass : MarkovEquivalent g h) : AgreesOnDiscriminatedTriples g h := by
  intro s p c t earlier first second
  have distinct : s ≠ t := fun same => (List.nodup_cons.mp first.simple).1
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr same))))
  let Sep := AncestorSeparator g s t
  have oldBlocked : MSeparated g Sep s t := baseMAG_ancestor_separator old first.nonadjacent
  have newBlocked : MSeparated h Sep s t := fun joins =>
    oldBlocked ((sameClass s t Sep distinct (fun e => e.2.1 rfl) (fun e => e.2.2 rfl)).mpr joins)
  exact (status_determined_by_separator old first
    (fun joins => oldBlocked ((active_walk_iff_mconnected g Sep s t distinct).mp joins))).trans
    ((status_determined_by_separator new second
      (fun joins => newBlocked ((active_walk_iff_mconnected h Sep s t distinct).mp joins))).symm)

theorem ordered_colliders_invariant_under_equivalence (old : BaseMAG g) (new : BaseMAG h)
    (sameClass : MarkovEquivalent g h) :
    ∀ x y z, ColliderWithOrder g x y z ↔ ColliderWithOrder h x y z := by
  have skeleton := equivalent_same_skeleton old new sameClass
  have unshielded (x y z : V) : UnshieldedCollider g x y z ↔ UnshieldedCollider h x y z :=
    ⟨equivalent_MAG_preserves_unshielded old new sameClass,
      equivalent_MAG_preserves_unshielded new old (MarkovEquivalent.symm sameClass)⟩
  exact ordered_colliders_agree old new skeleton unshielded
    (equivalent_MAGs_agree_on_discriminated old new sameClass)

theorem ordered_collider_heads_invariant (mag : BaseMAG g) {x b y : V}
    (collider : ColliderWithOrder g x b y) :
    InvariantHead g x b ∧ InvariantHead g y b :=
  ⟨fun _ other same => ((ordered_colliders_invariant_under_equivalence mag other same x b y).mp collider).1.1,
    fun _ other same => ((ordered_colliders_invariant_under_equivalence mag other same x b y).mp collider).1.2⟩

#print axioms equivalent_MAGs_agree_on_discriminated
#print axioms ordered_colliders_invariant_under_equivalence
#print axioms ordered_collider_heads_invariant

end CtfLean.InvariantOrderedColliders
