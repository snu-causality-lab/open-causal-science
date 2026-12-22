import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointGraph
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.SetEndpointAugmentation

namespace NPAdjustment.JointCanonicalAdjustment

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts NPAdjustment.SetEndpointAugmentation

variable {V : Type}

def properBackdoor (g : Diagram V) (sources : V → Prop) (target : V) : Diagram V :=
  ⟨JointGraph.Backdoor g.directed sources target, g.bidirected⟩

theorem ancestor_map {edge larger : Rel V} (included : Subrel edge larger) {x y : V}
    (path : Ancestor edge x y) : Ancestor larger x y := by
  induction path with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih (included e)

theorem ancestor_to_original {g : Diagram V} {sources : V → Prop} {target x y : V}
    (path : Ancestor (properBackdoor g sources target).directed x y) : Ancestor g.directed x y :=
  ancestor_map (fun {_ _} e => e.1) path

theorem untreated_path_retained {g : Diagram V} {sources : V → Prop} {target x y : V}
    (path : JointGraph.UntreatedPath g.directed sources x y) :
    Ancestor (properBackdoor g sources target).directed x y :=
  ancestor_map (fun {_ _} e => ⟨e.1, fun removed => e.2.1 removed.1⟩) path

private theorem retained_or_reaches_source {g : Diagram V} {sources : V → Prop} {target x y : V}
    (path : Ancestor g.directed x y) :
    Ancestor (properBackdoor g sources target).directed x y ∨
      ∃ a, sources a ∧ Ancestor (properBackdoor g sources target).directed x a := by
  induction path with
  | refl => exact .inl (.refl _)
  | @tail u v _ e ih =>
    rcases ih with kept | reached
    · by_cases removed : sources u ∧ ¬ sources v ∧ JointGraph.UntreatedPath g.directed sources v target
      · exact .inr ⟨u, removed.1, kept⟩
      · exact .inl (.tail kept ⟨e, removed⟩)
    · exact .inr reached

/-- Deletion of proper first arrows preserves all ancestors of the source
set, target and conditioning set jointly. A route intercepted by deletion
can end at the treated tail of the first deleted arrow. -/
theorem backdoor_closure_eq (g : Diagram V) (sources selected : V → Prop) (target : V) :
    closure (properBackdoor g sources target) sources target selected =
      closure g sources target selected := by
  funext x
  apply propext
  constructor
  · rintro ⟨v, seed, path⟩
    exact ⟨v, seed, ancestor_to_original path⟩
  · rintro ⟨v, seed, path⟩
    rcases retained_or_reaches_source (sources := sources) (target := target) path with kept | ⟨a, ha, p⟩
    · exact ⟨v, seed, kept⟩
    · exact ⟨a, .inl ha, p⟩

/-- A graphically permitted set that separates the treatment set from the outcome
in the graph supplied to this definition. Supply the proper back-door graph for adjustment. -/
def validFor (g : Diagram V) (sources : V → Prop) (target : V)
    (allowed selected : V → Prop) : Prop :=
  Subset selected allowed ∧ separated g sources target selected

def completion (g : Diagram V) (sources : V → Prop) (target : V)
    (allowed required : V → Prop) (v : V) : Prop :=
  allowed v ∧ closure g sources target required v

theorem required_in_completion {g : Diagram V} {sources allowed required : V → Prop} {target : V}
    (permitted : Subset required allowed) : Subset required (completion g sources target allowed required) :=
  fun {v} hv => ⟨permitted hv, ⟨v, .inr (.inr hv), .refl _⟩⟩

theorem completion_closure {g : Diagram V} {sources allowed required : V → Prop} {target : V}
    (permitted : Subset required allowed) :
    closure g sources target (completion g sources target allowed required) =
      closure g sources target required := by
  funext v
  apply propext
  constructor
  · rintro ⟨u, hs | ht | ⟨_, w, seed, onward⟩, path⟩
    · exact ⟨u, .inl hs, path⟩
    · exact ⟨u, .inr (.inl ht), path⟩
    · exact ⟨w, seed, ancestor_trans path onward⟩
  · rintro ⟨u, hs | ht | hr, path⟩
    · exact ⟨u, .inl hs, path⟩
    · exact ⟨u, .inr (.inl ht), path⟩
    · exact ⟨u, .inr (.inr (required_in_completion permitted hr)), path⟩

/-- A permitted set of required covariates has a valid extension exactly when
its completion within the combined ancestral graph is valid. -/
theorem has_valid_extension_iff_completion (g : Diagram V) (sources allowed required : V → Prop)
    (target : V) (different : ¬ sources target) (forbiddenTarget : ¬ allowed target)
    (forbiddenSources : ∀ a, sources a → ¬ allowed a) (permitted : Subset required allowed) :
    (∃ selected, validFor g sources target allowed selected ∧ Subset required selected) ↔
      validFor g sources target allowed (completion g sources target allowed required) := by
  constructor
  · rintro ⟨selected, ⟨allowedSelected, separatedSelected⟩, included⟩
    refine ⟨fun {_} hx => hx.1, ?_⟩
    apply (separated_iff_no_augmented_reach g sources _ target different
      (fun h => forbiddenTarget h.1) (fun a ha h => forbiddenSources a ha h.1)).mpr
    rw [completion_closure permitted]
    intro a ha reaches
    apply (separated_iff_no_augmented_reach g sources selected target different
      (fun h => forbiddenTarget (allowedSelected h))
      (fun u hu h => forbiddenSources u hu (allowedSelected h))).mp separatedSelected a ha
    apply Reach.inclusion _ reaches
    rintro x y ⟨hx, hy, edge⟩
    refine ⟨fun h => hx ⟨allowedSelected h, edge.1⟩,
      fun h => hy ⟨allowedSelected h, edge.2.1⟩, augment_mono (closure_mono included) edge⟩
  · intro h
    exact ⟨_, h, required_in_completion permitted⟩

end NPAdjustment.JointCanonicalAdjustment

#print axioms NPAdjustment.JointCanonicalAdjustment.backdoor_closure_eq
#print axioms NPAdjustment.JointCanonicalAdjustment.has_valid_extension_iff_completion
