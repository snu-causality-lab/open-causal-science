import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.AugmentedSeparation

/-!
The ancestral moral criterion and closure completion of a required set.
Here parent is the supplied proper-backdoor DAG and allowed is the set of
observed vertices outside the forbidden set.
-/

namespace NPAdjustment.DagAdjustmentCompletion

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts

variable {V : Type}

def dagView (parent : Rel V) : Diagram V := ⟨parent, fun _ _ => False⟩

private theorem dag_mark {parent : Rel V} {s t : V} {first last : Bool} :
    markedEdge (dagView parent) s first t last ↔
      (first = false ∧ last = true ∧ parent s t) ∨
      (first = true ∧ last = false ∧ parent t s) := by
  simp [markedEdge, dagView]

private theorem outgoing_from_collider {parent : Rel V} {within : V → Prop}
    {v t : V} {last : Bool} {inside : List V}
    (p : ColliderPath (dagView parent) within v true t last inside) : parent t v := by
  cases p with
  | single _ mark =>
    rcases dag_mark.mp mark with ⟨impossible, _, _⟩ | ⟨_, _, back⟩
    · cases impossible
    · exact back
  | prepend _ _ _ mark _ _ =>
    rcases dag_mark.mp mark with ⟨impossible, _, _⟩ | ⟨_, impossible, _⟩ <;> cases impossible

theorem dag_augmentation_iff_moral (parent : Rel V) (irrefl : ∀ v, ¬ parent v v)
    (within : V → Prop) (s t : V) :
    augment (dagView parent) within s t ↔ MoralEdge parent within s t := by
  constructor
  · rintro ⟨hs, ht, first, last, inside, path⟩
    cases path with
    | single different mark =>
      rcases dag_mark.mp mark with ⟨_, _, edge⟩ | ⟨_, _, edge⟩
      · exact ⟨different, hs, ht, .inl edge⟩
      · exact ⟨different, hs, ht, .inr (.inl edge)⟩
    | @prepend _ c _ _ _ _ _ different _ mark hc rest =>
      rcases dag_mark.mp mark with ⟨_, _, into⟩ | ⟨_, impossible, _⟩
      · exact ⟨different, hs, ht, .inr (.inr ⟨c, hc, into, outgoing_from_collider rest⟩)⟩
      · cases impossible
  · rintro ⟨different, hs, ht, direct | reverse | ⟨c, hc, fromS, fromT⟩⟩
    · exact ⟨hs, ht, false, true, [], .single different (dag_mark.mpr (.inl ⟨rfl, rfl, direct⟩))⟩
    · exact ⟨hs, ht, true, false, [], .single different (dag_mark.mpr (.inr ⟨rfl, rfl, reverse⟩))⟩
    · have hsc : s ≠ c := fun h => irrefl c (h ▸ fromS)
      have hct : c ≠ t := fun h => irrefl t (h ▸ fromT)
      exact ⟨hs, ht, false, false, [c], .prepend hsc different (by simp)
        (dag_mark.mpr (.inl ⟨rfl, rfl, fromS⟩)) hc
          (.single hct (dag_mark.mpr (.inr ⟨rfl, rfl, fromT⟩)))⟩

def Valid (parent : Rel V) (a y : V) (allowed selected : V → Prop) : Prop :=
  Subset selected allowed ∧ MSeparated (dagView parent) selected a y

def Completion (parent : Rel V) (a y : V) (allowed required : V → Prop) (v : V) : Prop :=
  allowed v ∧ AncestorClosure (dagView parent) a y required v

theorem separated_iff_moral_disconnected (parent : Rel V) (irrefl : ∀ v, ¬ parent v v)
    (a y : V) (z : V → Prop) (different : a ≠ y) (za : ¬ z a) (zy : ¬ z y) :
    MSeparated (dagView parent) z a y ↔
      ¬ Reach (Residual (MoralEdge parent (AncestorClosure (dagView parent) a y z)) z) a y := by
  have hEq : avoiding (augment (dagView parent) (AncestorClosure (dagView parent) a y z)) z =
      Residual (MoralEdge parent (AncestorClosure (dagView parent) a y z)) z := by
    funext s t
    apply propext
    rw [avoiding, Residual, dag_augmentation_iff_moral parent irrefl]
    exact ⟨fun ⟨h1,h2,h3⟩ => ⟨h3,h1,h2⟩, fun ⟨h1,h2,h3⟩ => ⟨h2,h3,h1⟩⟩
  have h := augmented_characterization (dagView parent) a y z different za zy
  rw [hEq] at h
  exact not_congr h

theorem completion_contains {parent : Rel V} {a y : V} {allowed req : V → Prop}
    (permitted : Subset req allowed) : Subset req (Completion parent a y allowed req) :=
  fun {v} h => ⟨permitted h, ⟨v, .inr (.inr h), .refl _⟩⟩

theorem completion_ancestry {parent : Rel V} {a y : V} {allowed req : V → Prop}
    (permitted : Subset req allowed) :
    AncestorClosure (dagView parent) a y (Completion parent a y allowed req) =
      AncestorClosure (dagView parent) a y req := by
  funext v
  apply propext
  constructor
  · rintro ⟨u, hA | hY | ⟨_, hAux⟩, path⟩
    · exact ⟨u, .inl hA, path⟩
    · exact ⟨u, .inr (.inl hY), path⟩
    · obtain ⟨target, member, second⟩ := hAux
      exact ⟨target, member, ancestor_trans path second⟩
  · rintro ⟨u, hA | hY | hReq, path⟩
    · exact ⟨u, .inl hA, path⟩
    · exact ⟨u, .inr (.inl hY), path⟩
    · exact ⟨u, .inr (.inr (completion_contains permitted hReq)), path⟩

/-- A permitted required set has a valid extension iff its canonical
ancestor completion is valid. No monotonicity of adjustment validity is used. -/
theorem has_valid_extension_iff_completion' (parent : Rel V)
    (irrefl : ∀ v, ¬ parent v v) (a y : V) (different : a ≠ y)
    (allowed req : V → Prop) (forbA : ¬ allowed a) (forbY : ¬ allowed y)
    (permitted : Subset req allowed) :
    (∃ z : V → Prop, Valid parent a y allowed z ∧ Subset req z) ↔
      Valid parent a y allowed (Completion parent a y allowed req) := by
  constructor
  · rintro ⟨z, ⟨allowedZ, sep⟩, inside⟩
    refine ⟨fun {_} h => h.1, ?_⟩
    apply (separated_iff_moral_disconnected parent irrefl a y _
      different (fun h => forbA h.1) (fun h => forbY h.1)).mpr
    rw [completion_ancestry permitted]
    intro conn
    apply (separated_iff_moral_disconnected parent irrefl a y z different
      (fun ha => forbA (allowedZ ha)) (fun hy => forbY (allowedZ hy))).mp sep
    apply Reach.inclusion _ conn
    rintro s t ⟨edge, hs, ht⟩
    refine ⟨moral_mono (fun {_} h => ?_) edge, ?_, ?_⟩
    · rcases h with ⟨u, hA | hY | hQ, path⟩
      · exact ⟨u, .inl hA, path⟩
      · exact ⟨u, .inr (.inl hY), path⟩
      · exact ⟨u, .inr (.inr (inside hQ)), path⟩
    · exact fun hz => hs ⟨allowedZ hz, edge.2.1⟩
    · exact fun hz => ht ⟨allowedZ hz, edge.2.2.1⟩
  · intro h
    exact ⟨_, h, completion_contains permitted⟩

end NPAdjustment.DagAdjustmentCompletion

#print axioms NPAdjustment.DagAdjustmentCompletion.dag_augmentation_iff_moral
#print axioms NPAdjustment.DagAdjustmentCompletion.has_valid_extension_iff_completion'
