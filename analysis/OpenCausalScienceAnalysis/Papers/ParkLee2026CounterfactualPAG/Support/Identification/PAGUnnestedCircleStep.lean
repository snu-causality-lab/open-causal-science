import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedPrefixContexts
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelUniformVisibility
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalMAGToPc

/-! The directed-first case of the circle-input argument. An invisible
loyal MAG edge after a directed circle input has a shortcut in the
original PAG with an invariant head at its endpoint. -/
namespace CtfLean.PAGUnnestedCircleStep

open BowDownward LatentProjection MSeparation LEGMarkSelection LEGMarkEquivalence
open LoyalMAGCompletion InvariantMarkBalance InvariantDiscriminatingPrefix
open MaximalProjectionCompletion InvisibleMAGBow
open PAGUnnestedPrefixContexts PAGParallelPrefixPc PAGRootedCompletion PAGSemanticCircleBuckets
open PAGVisibleColliderTransfer
open private head_follows_circle_walk invariant_spouses_cross_circle_walk from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
open private collider_walk_with_retargeted_parents invariant_path_head_and_parents from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGParallelUniformVisibility
open private invisible_walk_gives_adjacency from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InvisibleMAGBow
open private original_visible_excludes_opposite_head from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGLoyalMAGToPc

variable {V : Type} {reference mag : Diagram V}

private theorem short_heads_end {target x z : V}
    (path : InvariantParentColliderPrefix reference target x [] z) : InvariantHead reference x z := by
  cases path with
  | edge seen => exact seen

private theorem retarget_visibility_source (ref : BaseMAG reference) (finite : FiniteExogenous.Enumerated V)
    (balance : InvariantHeadBalance reference)
    {target d old replacement : V} {middle : List V}
    (route : InvariantParentColliderPrefix reference target d middle old)
    (same : bucketOf reference old = bucketOf reference replacement) :
    InvariantParentColliderPrefix reference target d middle replacement := by
  induction route with
  | edge head =>
    exact .edge (head_follows_circle_walk ref balance head (Quotient.exact same)).2
  | @prepend d p inside endpoint head parent reverse suffix ih =>
    have back : InvariantHead reference (inside.headD replacement) p := by
      cases inside with
      | nil =>
        exact (invariant_spouses_cross_circle_walk ref finite balance (Quotient.exact same)
          ⟨short_heads_end suffix,reverse⟩).2
      | cons first remaining => exact reverse
    exact .prepend head parent back (ih same)

private theorem directed_visible_source_moved_is_still_adjacent (ref : BaseMAG reference)
    (finite : FiniteExogenous.Enumerated V) (balance : InvariantHeadBalance reference)
    (valid : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    {p z x : V} (same : bucketOf reference p = bucketOf reference z)
    (invisible : InvisibleDirectedEdge mag z x) : ¬ InvariantVisibility reference p x := by
  rintro ⟨_,d,middle,simple,absent,route⟩
  have skeleton := equivalent_same_skeleton ref valid equiv
  have noTarget : d ≠ x := fun eq => (List.nodup_cons.mp simple).1 (List.mem_append.mpr (.inr (by simp [eq])))
  have distinct : d ≠ z := by
    intro equal
    subst d
    exact absent ((skeleton z x).mpr (.inl invisible.1))
  have moved := retarget_visibility_source ref finite balance route same
  obtain ⟨start,walk,_⟩ := moved.mixed_parent_route mag valid equiv
  obtain ⟨_,parents⟩ := invariant_path_head_and_parents moved
  have actual := collider_walk_with_retargeted_parents walk (fun v member => parents v member mag valid equiv)
  exact absent ((skeleton d x).mpr (invisible_walk_gives_adjacency invisible distinct noTarget actual))

/-- The shortcut respects original visibility, including visibility
certified by a longer invariant collider witness. -/
theorem invisible_step_after_circle_parent (ref : BaseMAG reference) (finite : FiniteExogenous.Enumerated V)
    (balance : InvariantHeadBalance reference) (valid : BaseMAG mag) (equiv : MarkovEquivalent reference mag)
    (rank : BucketRank reference)
    (order : ∀ p x, possibleParent reference p x → bucketOf reference p ≠ bucketOf reference x →
      rank (bucketOf reference p) < rank (bucketOf reference x))
    {p z x : V} (same : bucketOf reference p = bucketOf reference z)
    (outside : bucketOf reference p ≠ bucketOf reference x)
    (into : mag.directed p z) (out : InvisibleDirectedEdge mag z x) :
    PcIncidence reference p false x true := by
  have different : p ≠ z := fun eq => valid.acyclic p z into (eq ▸ .refl p)
  have noTarget : p ≠ x := fun eq => outside (congrArg (bucketOf reference) eq)
  have toX : Ancestor mag.directed p x := .tail (.tail (.refl p) into) out.1
  have edge : markedEdge mag p false z true := .inl ⟨rfl,rfl,into⟩
  have shortcut := invisible_walk_gives_adjacency out different noTarget (.single edge)
  have arrow : mag.directed p x := shortcut.elim id (fun reverse =>
    reverse.elim (fun back => (valid.acyclic x p back toX).elim)
      (fun pair => ((valid.ancestral p x pair).1 toX).elim))
  have adjacent (a b : V) : GraphAdj reference a b ↔ GraphAdj mag a b :=
    equivalent_same_skeleton ref valid equiv a b
  have forward : possibleParent reference p x := ⟨(adjacent p x).mpr (.inl arrow),by
    intro back
    exact (back mag valid equiv).elim (fun rev => valid.acyclic p x arrow (.tail (.refl x) rev))
      (fun pair => (valid.ancestral x p pair).2 toX)⟩
  have headAtX : InvariantHead reference p x := by
    apply Classical.byContradiction
    intro missing
    have back : possibleParent reference x p := ⟨(adjacent x p).mpr (.inr (.inl arrow)),missing⟩
    exact (Nat.lt_asymm (order p x forward outside)) (order x p back (Ne.symm outside))
  exact ⟨forward.1,directed_visible_source_moved_is_still_adjacent ref finite balance valid equiv same out,
    original_visible_excludes_opposite_head valid equiv (.inl arrow),nofun,fun _ => headAtX⟩

#print axioms invisible_step_after_circle_parent

end CtfLean.PAGUnnestedCircleStep
