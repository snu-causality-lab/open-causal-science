import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.HeadSaturatedSpouseStep

/-! The invariant spouse chain either reaches an invariant spouse of the
shortcut vertex or reaches its end with an arrow into that vertex. -/

namespace CtfLean.HeadSaturatedSpouseScan

open BowDownward LatentProjection MaximalProjectionCompletion
open LEGMarkSelection LEGMarkEquivalence LoyalMAGCompletion InvariantMarkBalance
open InvariantUnshieldedColliders LoyalHeadSaturatedPaths InvariantSpouseDiscrimination
open HeadSaturatedSpouseStep

variable {V : Type} {base : Diagram V}

inductive InvariantSpouseRoute (base : Diagram V) : V → List V → V → Prop
  | here (x : V) : InvariantSpouseRoute base x [] x
  | step : Spouses (headSaturated base) x y → InvariantSpouseRoute base y rest t →
      InvariantSpouseRoute base x (y :: rest) t

private inductive TailHistory (base : Diagram V) (z : V) : V → List V → Prop
  | variableTail : (headSaturated base).directed x z → ¬ InvariantTail base x z → TailHistory base z x []
  | invariantTail : Spouses (headSaturated base) y x → InvariantTail base y z →
      TailHistory base z x prior → TailHistory base z y (x :: prior)

private theorem TailHistory.to_parent_run {z x s : V} {past : List V}
    (history : TailHistory base z x past) (incoming : Spouses (headSaturated base) s x) :
    ∃ inside final, x :: past = inside ++ [final] ∧
      InvariantSpouseParentRun base z s inside final ∧
      (headSaturated base).directed final z ∧ ¬ InvariantTail base final z := by
  induction history generalizing s with
  | variableTail edge variableAtTail => exact ⟨[], _, rfl, .edge incoming, edge, variableAtTail⟩
  | invariantTail backward fixed _ ih =>
    obtain ⟨inside, final, eq, run, edge, variableAtTail⟩ := ih backward
    exact ⟨_ :: inside, final, congrArg (List.cons _) eq, .prepend incoming fixed run, edge, variableAtTail⟩

private theorem last_of_nonempty {xs : List V} (nonempty : xs ≠ []) : ∃ prior last, xs = prior ++ [last] := by
  induction xs with
  | nil => exact (nonempty rfl).elim
  | cons x rest ih =>
    by_cases restEmpty : rest = []
    · exact ⟨[], x, by rw [restEmpty]; rfl⟩
    · obtain ⟨prior, last, eq⟩ := ih restEmpty
      exact ⟨x :: prior, last, congrArg (List.cons x) eq⟩

private theorem flipped_spouses {g : Diagram V} {a b : V} (pair : Spouses g a b) : Spouses g b a :=
  pair.elim Or.inr Or.inl

private theorem move_to_after (x : V) (before after : List V) :
    (x :: (before ++ after)).Perm (before ++ x :: after) := by
  induction before with
  | nil => exact .refl _
  | cons y rest ih => exact (List.Perm.swap y x _).trans (.cons y ih)

private theorem invariant_spouse_scan_from_history (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {z start final : V} {after : List V} (route : InvariantSpouseRoute base start after final)
    {past : List V} (history : TailHistory base z start past)
    (starts : (headSaturated base).directed start z)
    (simple : (start :: (after ++ (past ++ [z]))).Nodup) :
    (∃ found ∈ after, Spouses (headSaturated base) found z) ∨ (headSaturated base).directed final z := by
  induction route generalizing past with
  | here => exact .inr starts
  | @step x y rest t forward next ih =>
    have xy : x ≠ y := fun eq => (ancestral x y forward).1 (eq ▸ .refl x)
    have xz : x ≠ z := fun eq => acyclic starts (eq ▸ .refl x)
    have yz : y ≠ z := by
      intro eq
      subst y
      have remaining := (List.nodup_cons.mp (List.nodup_cons.mp simple).2).1
      apply remaining
      exact List.mem_append_right rest (List.mem_append_right past List.mem_cons_self)
    have appears : GraphAdj base y z := by
      apply Classical.byContradiction
      intro absent
      have reversed := flipped_spouses forward
      cases history with
      | variableTail edge varies =>
        rcases edge.2 with fixed | impossible
        · have head : InvariantHead base y x := reversed.elim (fun e => e.2.1) (fun e => e.2.2)
          exact absent (invariant_head_followed_by_circle_shields mag yz head ⟨fixed.2, varies⟩ edge.1)
        · exact impossible.2.elim
      | invariantTail backward fixed earlier =>
        rename_i previous older
        obtain ⟨inside, anchor, eq, run, edge, varies⟩ :=
          (TailHistory.invariantTail backward fixed earlier : TailHistory base z x (previous :: older)).to_parent_run reversed
        have nonempty : inside ≠ [] := by
          intro empty
          subst inside
          cases eq
        obtain ⟨prior, predecessor, form⟩ := last_of_nonempty nonempty
        subst inside
        apply invariant_spouse_parent_run_blocks_circle_tail mag run ?_ absent edge varies
        have swapped : (y :: x :: (rest ++ ((previous :: older) ++ [z]))).Nodup :=
          (List.Perm.nodup_iff (List.Perm.swap y x _)).mp simple
        have part : (y :: x :: ((previous :: older) ++ [z])).Nodup :=
          ((List.sublist_append_right rest ((previous :: older) ++ [z])).cons_cons x |>.cons_cons y).nodup swapped
        rw [← List.cons_append, eq, List.append_assoc] at part
        simpa only [List.append_assoc, List.singleton_append] using part
    rcases invariant_spouse_chain_step mag balance (Ne.symm xy) xz yz
      (flipped_spouses forward) starts appears with nextArrow | shortcut
    · have result : (∃ found ∈ rest, Spouses (headSaturated base) found z) ∨
          (headSaturated base).directed t z := by
        by_cases fixed : InvariantTail base y z
        · have arranged : (y :: (rest ++ ((x :: past) ++ [z]))).Nodup := by
            have perm := (move_to_after x rest (past ++ [z])).cons y
            exact perm.nodup_iff.mp ((List.Perm.nodup_iff (List.Perm.swap y x _)).mp simple)
          exact ih (.invariantTail (flipped_spouses forward) fixed history) nextArrow arranged
        · have slight := (List.nodup_cons.mp simple).2
          have ordered : (y :: (rest ++ ([] ++ [z]))).Nodup := by
            have shorter := (List.sublist_append_right past [z]).append_left rest
            exact (shorter.cons_cons y).nodup slight
          exact ih (.variableTail nextArrow fixed) nextArrow ordered
      rcases result with ⟨meeting, has, spouse⟩ | endpoint
      · exact .inl ⟨meeting, List.mem_cons_of_mem _ has, spouse⟩
      · exact .inr endpoint
    · exact .inl ⟨y, List.mem_cons_self, shortcut⟩

/-- Along a simple invariant-spouse chain avoiding z, a variable tail
into z forces a later invariant spouse of z or an arrow into z at the end. -/
theorem variable_tail_spouse_route_scan (mag : BaseMAG base)
    (balance : InvariantHeadBalance base) (acyclic : Acyclic (headSaturated base))
    (ancestral : ∀ x y, Spouses (headSaturated base) x y →
      ¬ Ancestor (headSaturated base).directed x y ∧ ¬ Ancestor (headSaturated base).directed y x)
    {z start final : V} {after : List V} (route : InvariantSpouseRoute base start after final)
    (starts : (headSaturated base).directed start z) (variableTail : ¬ InvariantTail base start z)
    (simple : (start :: (after ++ [z])).Nodup) :
    (∃ found ∈ after, Spouses (headSaturated base) found z) ∨ (headSaturated base).directed final z :=
  invariant_spouse_scan_from_history mag balance acyclic ancestral route
    (.variableTail starts variableTail) starts simple

#print axioms variable_tail_spouse_route_scan

end CtfLean.HeadSaturatedSpouseScan
