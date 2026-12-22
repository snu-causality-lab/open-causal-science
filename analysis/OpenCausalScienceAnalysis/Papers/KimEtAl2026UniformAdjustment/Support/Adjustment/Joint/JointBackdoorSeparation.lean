import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.ConditionIIPaths
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks

/-! Proper-back-door separation transfers for a set of treatments. -/

namespace NPAdjustment.JointBackdoorSeparation

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open CtfLean.MSeparation CtfLean.MActiveWalks
open NPAdjustment.ConditionII (SafeVertex ancestor_of_subrelation marked_forward_of_tail)

variable {V : Type} {g : Diagram V} {A roots : V → Prop}

def cut (g : Diagram V) (A roots : V → Prop) : Diagram V :=
  ⟨fun x y => g.directed x y ∧ ¬ (A x ∧ roots y), g.bidirected⟩

private theorem sub_directed : Subrel (cut g A roots).directed g.directed :=
  fun {_ _} edge => edge.1

theorem ancestor_to_allowed {x y : V} (path : Ancestor g.directed x y)
    (safe : SafeVertex g roots y) : Ancestor (cut g A roots).directed x y := by
  induction path with
  | refl => exact .refl _
  | @tail u y _ e ih =>
    have prev : SafeVertex g roots u :=
      fun w starts reaches => safe w starts (.tail reaches e)
    exact .tail (ih prev) ⟨e, fun deleted => safe y deleted.2 (.refl _)⟩

/-- An interrupted ancestral route can stop at the first deleted arrow's source. -/
theorem ancestor_or_treatment {x y : V} (path : Ancestor g.directed x y) :
    Ancestor (cut g A roots).directed x y ∨
      ∃ a, A a ∧ Ancestor (cut g A roots).directed x a := by
  induction path with
  | refl => exact .inl (.refl _)
  | @tail u y _ edge ih =>
    rcases ih with remains | reaches
    · by_cases removed : A u ∧ roots y
      · exact .inr ⟨u, removed.1, remains⟩
      · exact .inl (.tail remains ⟨edge, removed⟩)
    · exact .inr reaches

private theorem marked_to_cut {x y : V} {i o : Bool} (edge : markedEdge g x i y o)
    (forward : i = false → ¬ (A x ∧ roots y))
    (backward : o = false → ¬ (A y ∧ roots x)) :
    markedEdge (cut g A roots) x i y o := by
  rcases edge with ⟨tail, head, e⟩ | ⟨head, tail, e⟩ | spouse
  · exact .inl ⟨tail, head, e, forward tail⟩
  · exact .inr (.inl ⟨head, tail, e, backward tail⟩)
  · exact .inr (.inr spouse)

private theorem marked_from_cut {x y : V} {i o : Bool}
    (edge : markedEdge (cut g A roots) x i y o) : markedEdge g x i y o := by
  rcases edge with ⟨tail, head, e, _⟩ | ⟨head, tail, e, _⟩ | spouse
  · exact .inl ⟨tail, head, e⟩
  · exact .inr (.inl ⟨head, tail, e⟩)
  · exact .inr (.inr spouse)

private theorem turn_to_cut {selected : V → Prop}
    {x : V} {i o : Bool} (turn : ActiveAt g selected x i o)
    (opens : ∀ u, AncestorOfCondition g selected u →
      AncestorOfCondition (cut g A roots) selected u) :
    ActiveAt (cut g A roots) selected x i o :=
  ⟨fun both => opens _ (turn.1 both), turn.2⟩

private theorem turn_to_original {selected : V → Prop}
    {x : V} {i o : Bool} (turn : ActiveAt (cut g A roots) selected x i o) :
    ActiveAt g selected x i o := by
  refine ⟨?_, turn.2⟩
  intro both
  obtain ⟨q, hq, anc⟩ := turn.1 both
  exact ⟨q, hq, ancestor_of_subrelation sub_directed anc⟩

private theorem walk_to_original {selected : V → Prop} {x y : V}
    {i o : Bool} {inside : List V}
    (walk : MixedWalk (cut g A roots) (ActiveAt (cut g A roots) selected) x i y o inside) :
    MixedWalk g (ActiveAt g selected) x i y o inside := by
  induction walk with
  | edge edge => exact .edge (marked_from_cut edge)
  | prepend edge turn _ ih => exact .prepend (marked_from_cut edge) (turn_to_original turn) ih

private theorem walk_to_cut_of_head_at_treatments {selected : V → Prop} {x y : V}
    {i o : Bool} {inside : List V}
    (walk : MixedWalk g (ActiveAt g selected) x i y o inside)
    (headStart : A x → i = true) (headEnd : A y → o = true)
    (headInternal : ∀ u, A u → selected u)
    (opens : ∀ u, AncestorOfCondition g selected u →
      AncestorOfCondition (cut g A roots) selected u) :
    MixedWalk (cut g A roots) (ActiveAt (cut g A roots) selected) x i y o inside := by
  induction walk with
  | edge e =>
    exact .edge (marked_to_cut e
      (fun tail removed => Bool.noConfusion (tail.symm.trans (headStart removed.1)))
      (fun tail removed => Bool.noConfusion (tail.symm.trans (headEnd removed.1))))
  | @prepend x u y i incoming outgoing o _ e turn _ ih =>
    have atU : A u → incoming = true ∧ outgoing = true := by
      intro ha
      exact Classical.byContradiction (fun nc => turn.2 nc (headInternal u ha))
    exact .prepend (marked_to_cut e
      (fun tail removed => Bool.noConfusion (tail.symm.trans (headStart removed.1)))
      (fun tail removed => Bool.noConfusion (tail.symm.trans ((atU removed.1).1))))
      (turn_to_cut turn opens) (ih (fun ha => (atU ha).2) headEnd)

theorem conditioned_treatments_connection_iff {selected : V → Prop} {x y : V}
    (allSelected : ∀ a, A a → selected a) (hx : ¬ A x) (hy : ¬ A y) :
    MConnected g selected x y ↔ MConnected (cut g A roots) selected x y := by
  constructor
  · rintro ⟨i, o, inside, walk, simple⟩
    have opens (u : V) (opened : AncestorOfCondition g selected u) :
        AncestorOfCondition (cut g A roots) selected u := by
      obtain ⟨q, hq, route⟩ := opened
      rcases ancestor_or_treatment (A := A) (roots := roots) route with kept | ⟨a, ha, kept⟩
      · exact ⟨q, hq, kept⟩
      · exact ⟨a, allSelected a ha, kept⟩
    exact ⟨i, o, inside, walk_to_cut_of_head_at_treatments walk
      (fun ha => (hx ha).elim) (fun ha => (hy ha).elim) allSelected opens, simple⟩
  · rintro ⟨i, o, inside, walk, simple⟩
    exact ⟨i, o, inside, walk_to_original walk, simple⟩

private theorem walk_to_cut_off_treatments {selected : V → Prop} {x y : V}
    {i o : Bool} {inside : List V}
    (walk : MixedWalk g (ActiveAt g selected) x i y o inside)
    (hx : ¬ A x) (hy : ¬ A y) (noInternal : ∀ u ∈ inside, ¬ A u)
    (opens : ∀ u, AncestorOfCondition g selected u →
      AncestorOfCondition (cut g A roots) selected u) :
    MixedWalk (cut g A roots) (ActiveAt (cut g A roots) selected) x i y o inside := by
  induction walk with
  | edge e =>
    exact .edge (marked_to_cut e (fun _ h => hx h.1) (fun _ h => hy h.1))
  | @prepend x u y i incoming outgoing o rest e turn _ ih =>
    have hu := noInternal u List.mem_cons_self
    exact .prepend (marked_to_cut e (fun _ h => hx h.1) (fun _ h => hu h.1))
      (turn_to_cut turn opens)
      (ih hu hy (fun v hv => noInternal v (List.mem_cons_of_mem u hv)))

private theorem last_treatment_suffix {selected : V → Prop} {x y : V}
    {i o : Bool} {inside : List V}
    (walk : MixedWalk g (ActiveAt g selected) x i y o inside) :
    (∀ u ∈ inside, ¬ A u) ∨ ∃ a j rest,
      A a ∧ MixedWalk g (ActiveAt g selected) a j y o rest ∧ (∀ u ∈ rest, ¬ A u) := by
  induction walk with
  | edge _ => exact .inl (by simp)
  | @prepend x u y i incoming outgoing o rest _ _ tail ih =>
    rcases ih with off | suffix
    · by_cases hu : A u
      · exact .inr ⟨u, outgoing, rest, hu, tail, off⟩
      · exact .inl (by
          intro v member
          rcases List.mem_cons.mp member with equal | inner
          · exact equal.symm ▸ hu
          · exact off v inner)
    · exact .inr suffix

private theorem safe_target_walk_to_cut {selected : V → Prop} {a y : V}
    {i o : Bool} {inside : List V}
    (walk : MixedWalk g (ActiveAt g selected) a i y o inside)
    (hy : ¬ A y) (noInternal : ∀ u ∈ inside, ¬ A u)
    (safeY : SafeVertex g roots y) (safeSelected : ∀ u, selected u → SafeVertex g roots u) :
    MixedWalk (cut g A roots) (ActiveAt (cut g A roots) selected) a i y o inside := by
  have opens (u : V) (opened : AncestorOfCondition g selected u) :
      AncestorOfCondition (cut g A roots) selected u := by
    obtain ⟨q, hq, route⟩ := opened
    exact ⟨q, hq, ancestor_to_allowed route (safeSelected q hq)⟩
  cases walk with
  | edge e =>
    exact .edge (marked_to_cut e (fun _ h => safeY y h.2 (.refl _)) (fun _ h => hy h.1))
  | @prepend _ u _ i incoming outgoing _ rest e turn tail =>
    have hu := noInternal u List.mem_cons_self
    have keep : i = false → ¬ (A a ∧ roots u) := by
      intro mark removed
      subst i
      have headU := (marked_forward_of_tail e).1
      cases outgoing with
      | false =>
        rcases tail_reaches_endpoint_or_condition tail rfl with reaches | ⟨q, hq, reaches⟩
        · exact safeY u removed.2 reaches
        · exact safeSelected q hq u removed.2 reaches
      | true =>
        obtain ⟨q, hq, reaches⟩ := turn.1 ⟨headU, rfl⟩
        exact safeSelected q hq u removed.2 reaches
    exact .prepend (marked_to_cut e keep (fun _ h => hu h.1)) (turn_to_cut turn opens)
      (walk_to_cut_off_treatments tail hu hy (fun v hv => noInternal v (List.mem_cons_of_mem u hv)) opens)

/-- For a permitted target, deleting proper causal first arrows preserves
connections to the treatment set, possibly changing the starting treatment. -/
theorem treated_connection_iff {selected : V → Prop} {y : V}
    (hy : ¬ A y) (safeY : SafeVertex g roots y)
    (safeSelected : ∀ u, selected u → SafeVertex g roots u) :
    (∃ a, A a ∧ MConnected g selected a y) ↔
      ∃ a, A a ∧ MConnected (cut g A roots) selected a y := by
  constructor
  · rintro ⟨a, ha, i, o, inside, walk, _⟩
    rcases last_treatment_suffix walk with off | ⟨b, j, rest, hb, tail, off⟩
    · have different : a ≠ y := fun equal => hy (equal ▸ ha)
      exact ⟨a, ha, (active_walk_iff_mconnected _ _ _ _ different).mp
        ⟨i, o, inside, safe_target_walk_to_cut walk hy off safeY safeSelected⟩⟩
    · have different : b ≠ y := fun equal => hy (equal ▸ hb)
      exact ⟨b, hb, (active_walk_iff_mconnected _ _ _ _ different).mp
        ⟨j, o, rest, safe_target_walk_to_cut tail hy off safeY safeSelected⟩⟩
  · rintro ⟨a, ha, i, o, inside, walk, simple⟩
    exact ⟨a, ha, i, o, inside, walk_to_original walk, simple⟩

theorem treatment_separation_iff {selected : V → Prop} {y : V}
    (hy : ¬ A y) (safeY : SafeVertex g roots y)
    (safeSelected : ∀ u, selected u → SafeVertex g roots u) :
    (∀ a, A a → MSeparated g selected a y) ↔
      ∀ a, A a → MSeparated (cut g A roots) selected a y := by
  constructor
  · intro sep a ha link
    obtain ⟨b, hb, original⟩ := (treated_connection_iff hy safeY safeSelected).mpr ⟨a, ha, link⟩
    exact sep b hb original
  · intro sep a ha link
    obtain ⟨b, hb, inCut⟩ := (treated_connection_iff hy safeY safeSelected).mp ⟨a, ha, link⟩
    exact sep b hb inCut

end NPAdjustment.JointBackdoorSeparation

#print axioms NPAdjustment.JointBackdoorSeparation.ancestor_or_treatment
#print axioms NPAdjustment.JointBackdoorSeparation.conditioned_treatments_connection_iff
#print axioms NPAdjustment.JointBackdoorSeparation.treatment_separation_iff
