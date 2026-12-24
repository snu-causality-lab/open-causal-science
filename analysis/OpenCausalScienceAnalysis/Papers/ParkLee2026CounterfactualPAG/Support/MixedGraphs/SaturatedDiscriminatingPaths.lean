import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.OrientationRuleSaturation

/-! In a saturated run, recorded collider triples along a discriminating
path force the parent marks needed by R4, and then the terminal collider
heads themselves. -/

namespace CtfLean.SaturatedDiscriminatingPaths

open BowDownward LatentProjection MSeparation
open LEGMarkEquivalence LEGMarkSelection DiscriminatingPathTransfer
open OrientationRuleRun OrientationRuleSaturation OrderedMAGTriples

variable {V : Type} {base : Diagram V} {marks : Marks V}

abbrev RecordedCollider (marks : Marks V) (x y z : V) : Prop :=
  marks.heads x y ∧ marks.heads z y

private theorem direction_excludes_reverse_head (mag : BaseMAG base) {x y : V}
    (arrow : base.directed x y) (reverse : HeadInto base y x) : False := by
  rcases reverse with backwards | spouses
  · exact mag.acyclic x y arrow (.tail (.refl y) backwards)
  · exact (mag.ancestral y x spouses).2 (.tail (.refl x) arrow)

private theorem prefix_recorded_triples {s q z : V} (prior later : List V)
    (whole : Triples (RecordedCollider marks) s (prior ++ q :: later) z) :
    Triples (RecordedCollider marks) s prior q := by
  induction prior generalizing s with
  | nil => trivial
  | cons next prior ih =>
    have following : (prior ++ q :: later).headD z = prior.headD q := by cases prior <;> rfl
    exact ⟨⟨whole.1.1, following ▸ whole.1.2⟩, ih whole.2⟩

private theorem path_simple_truncation {s q z t : V} {prior later : List V}
    (original : (s :: ((prior ++ q :: later) ++ [z,t])).Nodup) :
    (s :: (prior ++ [q,t])).Nodup := by
  apply List.Sublist.nodup _ original
  apply List.Sublist.cons_cons
  rw [List.append_assoc]
  apply List.Sublist.append (List.Sublist.refl prior)
  apply List.Sublist.cons_cons
  exact ((List.Sublist.refl [t]).cons z).trans (List.sublist_append_right later [z,t])

private theorem snoc_nonempty {vertices : List V} (nonempty : vertices ≠ []) :
    ∃ before last, vertices = before ++ [last] := by
  induction vertices with
  | nil => exact (nonempty rfl).elim
  | cons x tail ih =>
    by_cases empty : tail = []
    · subst tail
      exact ⟨[], x, rfl⟩
    · obtain ⟨before, last, view⟩ := ih empty
      exact ⟨x :: before, last, congrArg (List.cons x) view⟩

private theorem record_prefix {s p c t : V} (prior : List V)
    (marked : Triples (RecordedCollider marks) s (prior ++ [p]) c)
    (parents : ∀ q ∈ prior, marks.arrows q t) :
    ColliderParentPrefix marks t s prior p ∧ marks.heads c p := by
  induction prior generalizing s with
  | nil => exact ⟨.edge marked.1.1, marked.1.2⟩
  | cons q prior ih =>
    have following : (prior ++ [p]).headD c = prior.headD p := by cases prior <;> rfl
    obtain ⟨rest, last⟩ := ih marked.2 (fun v member => parents v (List.mem_cons_of_mem _ member))
    exact ⟨.prepend marked.1.1 (parents q List.mem_cons_self) (following ▸ marked.1.2) rest, last⟩

/-- Starting with the initial unshielded triple and moving along the
path, R1 and truncated noncollider R4 record every parent of its endpoint. -/
theorem saturated_records_discriminating_parents_of_respects {host : Diagram V}
    (mag : BaseMAG host) (saturated : Saturated base marks)
    (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj host x y)
    (respects : ∀ x y, marks.heads x y → HeadInto host x y) {s p c t : V} {prior : List V}
    (path : Discriminates host s p c t prior)
    (recorded : Triples (RecordedCollider marks) s (prior ++ [p]) c) :
    ∀ q ∈ prior ++ [p], marks.arrows q t := by
  have nonadjacent : ¬ GraphAdj base s t := fun e => path.nonadjacent ((skeleton s t).mp e)
  have distinct : s ≠ t := fun equal => (List.nodup_cons.mp path.simple).1
    (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_singleton.mpr equal))))
  have simple : (s :: ((prior ++ [p]) ++ [c,t])).Nodup := by
    simpa only [List.append_assoc, List.singleton_append] using path.simple
  have recordAt (n : Nat) : ∀ (before : List V) (q : V) (later : List V),
      before.length = n → prior ++ [p] = before ++ q :: later → marks.arrows q t := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro before q later count view
      have listed : q ∈ prior ++ [p] := by rw [view]; exact List.mem_append_right _ List.mem_cons_self
      have parent : host.directed q t := ReciprocalDiscriminatingPaths.discriminating_interior_parent path listed
      have noHead : ¬ HeadInto host t q := direction_excludes_reverse_head mag parent
      have adjacent : GraphAdj base q t := (skeleton q t).mpr (.inl parent)
      by_cases present : marks.arrows q t
      · exact present
      · have circle : marks.circleAt t q :=
          ⟨fun head => noHead (respects _ _ head), present⟩
        by_cases noPrefix : before = []
        · subst before
          change prior ++ [p] = q :: later at view
          have known : Triples (RecordedCollider marks) s (q :: later) c := view ▸ recorded
          exact (saturated _ _ (.r1 known.1.1 adjacent distinct nonadjacent circle)).elim
        · have earlier (x : V) (mem : x ∈ before) : marks.arrows x t := by
            obtain ⟨left, right, shape⟩ := List.append_of_mem mem
            have below : left.length < n := by
              rw [← count, shape, List.length_append, List.length_cons]
              omega
            apply ih left.length below left x (right ++ q :: later) rfl
            rw [view, shape, List.append_assoc, List.cons_append]
          have known : Triples (RecordedCollider marks) s before q :=
            prefix_recorded_triples before later (view ▸ recorded)
          have short : (s :: (before ++ [q,t])).Nodup :=
            path_simple_truncation (congrArg (fun middle => (s :: (middle ++ [c,t])).Nodup) view ▸ simple)
          obtain ⟨initial, last, shape⟩ := snoc_nonempty noPrefix
          subst before
          have built := record_prefix (t := t) initial known (fun x hx => earlier x (List.mem_append_left _ hx))
          have antecedent : DiscriminatingAntecedent base marks s last q t initial :=
            ⟨built.1, earlier last (List.mem_append_right _ List.mem_cons_self), built.2,
              adjacent, by simpa only [List.append_assoc, List.singleton_append] using short,
              nonadjacent⟩
          by_cases collider : TripleCollider base last q t
          · exact (saturated _ _ (.r4Collider antecedent circle collider)).elim
          · exact (saturated _ _ (.r4Noncollider antecedent circle collider)).elim
  intro q member
  obtain ⟨before, later, view⟩ := List.append_of_mem member
  exact recordAt before.length before q later rfl view

theorem saturated_records_discriminating_parents (mag : BaseMAG base) (run : OrientationRun base marks)
    (saturated : Saturated base marks) {s p c t : V} {prior : List V}
    (path : Discriminates base s p c t prior)
    (recorded : Triples (RecordedCollider marks) s (prior ++ [p]) c) :
    ∀ q ∈ prior ++ [p], marks.arrows q t :=
  saturated_records_discriminating_parents_of_respects mag saturated (fun _ _ => Iff.rfl)
    (fun x y marked => (orientation_run_marks_sound mag run).1 x y marked base mag
      (fun _ _ _ _ _ _ => Iff.rfl)) path recorded

theorem saturated_recognizes_discriminating_antecedent {host : Diagram V}
    (mag : BaseMAG host) (saturated : Saturated base marks)
    (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj host x y)
    (respects : ∀ x y, marks.heads x y → HeadInto host x y)
    {s p c t : V} {prior : List V}
    (path : Discriminates host s p c t prior)
    (recorded : Triples (RecordedCollider marks) s (prior ++ [p]) c) :
    DiscriminatingAntecedent base marks s p c t prior := by
  have parents := saturated_records_discriminating_parents_of_respects mag saturated skeleton
    respects path recorded
  have routed := record_prefix (t := t) prior recorded
    (fun q member => parents q (List.mem_append_left _ member))
  exact ⟨routed.1, parents p (List.mem_append_right _ List.mem_cons_self), routed.2,
    (skeleton c t).mpr path.final, path.simple,
    fun e => path.nonadjacent ((skeleton s t).mp e)⟩

theorem saturated_records_terminal_collider (mag : BaseMAG base) (run : OrientationRun base marks)
    (saturated : Saturated base marks) {s p c t : V} {prior : List V}
    (path : Discriminates base s p c t prior)
    (recorded : Triples (RecordedCollider marks) s (prior ++ [p]) c)
    (collider : TripleCollider base p c t) : RecordedCollider marks p c t := by
  have sound := orientation_run_marks_sound mag run
  have reflexive : MarkovEquivalent base base := fun _ _ _ _ _ _ => Iff.rfl
  have parents := saturated_records_discriminating_parents mag run saturated path recorded
  have pParent := parents p (List.mem_append_right _ List.mem_cons_self)
  have routed := record_prefix (t := t) prior recorded (fun q member => parents q (List.mem_append_left _ member))
  have antecedent : DiscriminatingAntecedent base marks s p c t prior :=
    ⟨routed.1, pParent, routed.2, path.final, path.simple, path.nonadjacent⟩
  have targetHead : marks.heads t c := by
    apply Classical.byContradiction
    intro missing
    have circle : marks.circleAt t c := ⟨missing, fun backwards =>
      direction_excludes_reverse_head mag (sound.2.1 _ _ backwards base mag reflexive) collider.2⟩
    exact saturated _ _ (.r4Collider antecedent circle collider)
  have firstHead : marks.heads p c := by
    apply Classical.byContradiction
    intro missing
    have circle : marks.circleAt p c := ⟨missing, fun backwards =>
      direction_excludes_reverse_head mag (sound.2.1 _ _ backwards base mag reflexive) collider.1⟩
    have adjacent : GraphAdj base p c :=
      collider.1.elim Or.inl (fun spouse => .inr (.inr spouse))
    exact saturated _ _ (.r2TailHead pParent targetHead adjacent circle)
  exact ⟨firstHead, targetHead⟩

/-- Every collider with finite order has both arrowheads in every
saturated run of the actual R0–R4 rules. -/
theorem saturated_records_all_ordered_colliders (mag : BaseMAG base)
    (run : OrientationRun base marks) (saturated : Saturated base marks) {x y z : V}
    (ordered : ColliderWithOrder base x y z) : RecordedCollider marks x y z := by
  have r0 := (orientation_run_marks_sound mag run).2.2
  have allOrders (n : Nat) : ∀ a b c,
      OrderedAtMost base n a b c → TripleCollider base a b c → RecordedCollider marks a b c := by
    induction n with
    | zero =>
      intro a b c order collider
      obtain ⟨_, _, different, absent⟩ := order
      have reverseAbsent : ¬ GraphAdj base c a := fun connected => absent (by
        rcases connected with forward | reverse | spouses
        · exact .inr (.inl forward)
        · exact .inl reverse
        · exact .inr (.inr (spouses.elim Or.inr Or.inl)))
      exact ⟨r0 _ _ ⟨c, different, absent, collider⟩,
        r0 _ _ ⟨a, different.symm, reverseAbsent, ⟨collider.2, collider.1⟩⟩⟩
    | succ n ih =>
      intro a b c order collider
      rcases order with shorter | ⟨s, p, t, prior, position, path, interior⟩
      · exact ih _ _ _ shorter collider
      · have records := Triples.imp (fun x y z h => ih x y z h.1 h.2 :
          ∀ x y z, OrderedAtMost base n x y z ∧ TripleCollider base x y z →
            RecordedCollider marks x y z) interior
        rcases position with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact saturated_records_terminal_collider mag run saturated path records collider
        · have terminal := saturated_records_terminal_collider mag run saturated path records
            ⟨collider.2, collider.1⟩
          exact ⟨terminal.2, terminal.1⟩
  obtain ⟨collider, n, order⟩ := ordered
  exact allOrders n _ _ _ order collider

#print axioms saturated_recognizes_discriminating_antecedent
#print axioms saturated_records_discriminating_parents
#print axioms saturated_records_terminal_collider
#print axioms saturated_records_all_ordered_colliders

end CtfLean.SaturatedDiscriminatingPaths
