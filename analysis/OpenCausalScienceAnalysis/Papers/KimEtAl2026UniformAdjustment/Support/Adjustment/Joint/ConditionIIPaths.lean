import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MSeparation

/-!
# Proper-backdoor path transfer for Condition II

The required transfer is for treatment-to-eligible-vertex comparisons, not
the treatment-to-outcome comparison (that may use deleted causal arrows).
Uses the CTF marked-walk and m-connection definitions, which allow bows.
-/

namespace NPAdjustment.ConditionII

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation

variable {V : Type} {g : Diagram V} {a : V} {witnessRoots : V → Prop}

def backdoor (g : Diagram V) (a : V) (witnessRoots : V → Prop) : Diagram V :=
  ⟨fun x y => g.directed x y ∧ (x ≠ a ∨ ¬ witnessRoots y), g.bidirected⟩

/-- An eligible endpoint or conditioner is not a descendant of a causal-path root. -/
def SafeVertex (g : Diagram V) (witnessRoots : V → Prop) (v : V) : Prop :=
  ∀ w, witnessRoots w → ¬ Ancestor g.directed w v

theorem ancestor_of_subrelation {r s : Rel V}
    (sub : Subrel r s) {x y : V} (path : Ancestor r x y) : Ancestor s x y := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih (sub edge)

theorem backdoor_ancestor_to_original {x y : V}
    (path : Ancestor (backdoor g a witnessRoots).directed x y) :
    Ancestor g.directed x y :=
  ancestor_of_subrelation (by intro s t edge; exact edge.1) path

/-- No path to an eligible vertex can traverse a deleted treatment edge. -/
theorem ancestor_to_safe_vertex {x y : V} (path : Ancestor g.directed x y)
    (safe : SafeVertex g witnessRoots y) :
    Ancestor (backdoor g a witnessRoots).directed x y := by
  induction path with
  | refl => exact .refl _
  | @tail prev y before edge ih =>
      have safePrev : SafeVertex g witnessRoots prev := by
        intro w root reaches
        exact safe w root (.tail reaches edge)
      exact .tail (ih safePrev) ⟨edge, .inr (fun root => safe y root (.refl y))⟩

/-- Any ancestral route either survives or can terminate just before a
deleted edge, at treatment. In particular, ancestry to {A,Y} survives. -/
theorem ancestor_or_to_treatment {x y : V} (path : Ancestor g.directed x y) :
    Ancestor (backdoor g a witnessRoots).directed x y ∨
      Ancestor (backdoor g a witnessRoots).directed x a := by
  induction path with
  | refl => exact .inl (.refl _)
  | @tail prev y _ edge ih =>
      rcases ih with reaches | toTreatment
      · by_cases prevIsA : prev = a
        · exact .inr (prevIsA ▸ reaches)
        · exact .inl (.tail reaches ⟨edge, .inl prevIsA⟩)
      · exact .inr toTreatment

theorem marked_to_backdoor {x y : V} {i o : Bool}
    (edge : markedEdge g x i y o)
    (keepsForward : i = false → x ≠ a ∨ ¬ witnessRoots y)
    (keepsBackward : o = false → y ≠ a ∨ ¬ witnessRoots x) :
    markedEdge (backdoor g a witnessRoots) x i y o := by
  rcases edge with forward | backward | spouse
  · exact .inl ⟨forward.1, forward.2.1, forward.2.2, keepsForward forward.1⟩
  · exact .inr (.inl ⟨backward.1, backward.2.1, backward.2.2, keepsBackward backward.2.1⟩)
  · exact .inr (.inr spouse)

theorem marked_from_backdoor {x y : V} {i o : Bool}
    (edge : markedEdge (backdoor g a witnessRoots) x i y o) :
    markedEdge g x i y o := by
  rcases edge with forward | backward | spouse
  · exact .inl ⟨forward.1, forward.2.1, forward.2.2.1⟩
  · exact .inr (.inl ⟨backward.1, backward.2.1, backward.2.2.1⟩)
  · exact .inr (.inr spouse)

theorem marked_forward_of_tail {x y : V} {o : Bool}
    (edge : markedEdge g x false y o) : o = true ∧ g.directed x y := by
  rcases edge with ⟨_, head, e⟩ | ⟨no, _⟩ | ⟨no, _⟩
  · exact ⟨head, e⟩
  · cases no
  · cases no

theorem active_turn_to_backdoor {condition : V → Prop}
    (eligible : ∀ v, condition v → SafeVertex g witnessRoots v)
    {v : V} {i o : Bool} (turn : ActiveAt g condition v i o) :
    ActiveAt (backdoor g a witnessRoots) condition v i o := by
  refine ⟨?_, turn.2⟩
  intro collider
  obtain ⟨q, hq, anc⟩ := turn.1 collider
  exact ⟨q, hq, ancestor_to_safe_vertex anc (eligible q hq)⟩

theorem active_walk_to_original {condition : V → Prop} {x y : V}
    {i o : Bool} {interior : List V}
    (path : MixedWalk (backdoor g a witnessRoots)
      (ActiveAt (backdoor g a witnessRoots) condition) x i y o interior) :
    MixedWalk g (ActiveAt g condition) x i y o interior := by
  induction path with
  | edge edge => exact .edge (marked_from_backdoor edge)
  | prepend edge turn _ ih =>
      apply MixedWalk.prepend (marked_from_backdoor edge) _ ih
      refine ⟨?_, turn.2⟩
      intro h
      obtain ⟨q, hq, anc⟩ := turn.1 h
      exact ⟨q, hq, backdoor_ancestor_to_original anc⟩

theorem active_walk_off_treatment {condition : V → Prop}
    (eligible : ∀ v, condition v → SafeVertex g witnessRoots v) {x y : V}
    {i o : Bool} {interior : List V}
    (path : MixedWalk g (ActiveAt g condition) x i y o interior)
    (start : x ≠ a) (finish : y ≠ a) (internal : ∀ v ∈ interior, v ≠ a) :
    MixedWalk (backdoor g a witnessRoots) (ActiveAt (backdoor g a witnessRoots) condition)
      x i y o interior := by
  induction path with
  | edge edge =>
      exact .edge (marked_to_backdoor edge (fun _ => .inl start) (fun _ => .inl finish))
  | prepend edge turn _ ih =>
      have here := internal _ List.mem_cons_self
      exact .prepend (marked_to_backdoor edge (fun _ => .inl start) (fun _ => .inl here))
        (active_turn_to_backdoor eligible turn)
        (ih here finish (fun v mem => internal v (List.mem_cons_of_mem _ mem)))

/-- With allowed target and conditioning, a simple treatment-to-target
active path cannot begin with a deleted proper causal-path edge. -/
theorem treatment_path_to_backdoor {condition : V → Prop}
    (eligible : ∀ v, condition v → SafeVertex g witnessRoots v)
    {y : V} {i o : Bool} {interior : List V}
    (path : MixedWalk g (ActiveAt g condition) a i y o interior)
    (finish : y ≠ a) (internal : ∀ v ∈ interior, v ≠ a)
    (target : SafeVertex g witnessRoots y) :
    MixedWalk (backdoor g a witnessRoots) (ActiveAt (backdoor g a witnessRoots) condition)
      a i y o interior := by
  cases path with
  | edge edge =>
      exact .edge (marked_to_backdoor edge
        (fun _ => .inr (fun root => target _ root (.refl _))) (fun _ => .inl finish))
  | @prepend x next stop inSource incoming outgoing inTarget rest head turn suffix =>
      have nextNotA := internal _ List.mem_cons_self
      have firstKept : i = false → ¬ witnessRoots next := by
        intro tail root
        subst i
        have headAtNext := (marked_forward_of_tail head).1
        cases outgoing with
        | false =>
            rcases tail_reaches_endpoint_or_condition suffix rfl with reaches | opens
            · exact target next root reaches
            · obtain ⟨q, hq, reaches⟩ := opens
              exact eligible q hq next root reaches
        | true =>
            obtain ⟨q, hq, reaches⟩ := turn.1 ⟨headAtNext, rfl⟩
            exact eligible q hq next root reaches
      exact .prepend (marked_to_backdoor head (fun tail => .inr (firstKept tail))
          (fun _ => .inl nextNotA))
        (active_turn_to_backdoor eligible turn)
        (active_walk_off_treatment eligible suffix nextNotA finish
          (fun v mem => internal v (List.mem_cons_of_mem _ mem)))

/-- The treatment connection used by the Condition II proof is unchanged
by proper-backdoor deletion for its allowed endpoint and conditioners. -/
theorem treatment_mconnected_iff_backdoor {condition : V → Prop}
    (eligible : ∀ v, condition v → SafeVertex g witnessRoots v)
    {y : V} (target : SafeVertex g witnessRoots y) :
    MConnected g condition a y ↔
      MConnected (backdoor g a witnessRoots) condition a y := by
  constructor
  · rintro ⟨i, o, interior, path, simple⟩
    have noRepeatA := (List.nodup_cons.mp simple).1
    have finish : y ≠ a := by
      intro eq
      exact noRepeatA (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))
    have internal : ∀ v ∈ interior, v ≠ a := by
      intro v mem eq
      subst v
      exact noRepeatA (List.mem_append_left _ mem)
    exact ⟨i, o, interior, treatment_path_to_backdoor eligible path finish internal target, simple⟩
  · rintro ⟨i, o, interior, path, simple⟩
    exact ⟨i, o, interior, active_walk_to_original path, simple⟩

#print axioms treatment_mconnected_iff_backdoor
#print axioms ancestor_or_to_treatment

end NPAdjustment.ConditionII
