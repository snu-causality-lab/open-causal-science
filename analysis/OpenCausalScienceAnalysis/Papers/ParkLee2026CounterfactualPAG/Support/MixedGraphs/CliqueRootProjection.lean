import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootRecording
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.ObservedProjection

/-! Realize the same finite SCM as a full latent-root model whose ordinary
projection contains exactly the permitted edges. -/

namespace CtfLean.CliqueRootRecording

open WorldTerms FiniteExogenous FiniteProductLaw HiddenElimination ObservedProjection
open scoped BigOperators

variable {V : Type} {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable {model : PositiveModel Value graph bidirected}

namespace Presentation

abbrev EdgeRoot (bidirected : V → V → Prop) := {edge : V × V // bidirected edge.1 edge.2}

abbrev PaddedRootValue (roots : Presentation model) : roots.Root ⊕ EdgeRoot bidirected → Type
  | .inl root => roots.RootValue root
  | .inr _ => Unit

def paddedScope (roots : Presentation model) : roots.Root ⊕ EdgeRoot bidirected → V → Prop
  | .inl root, x => roots.scope root x
  | .inr edge, x => x = edge.val.1 ∨ x = edge.val.2

def paddedSCM (roots : Presentation model) : RootSCM Value roots.PaddedRootValue graph where
  scope := roots.paddedScope
  mechanism x localRoots := roots.localResponse x (fun root => localRoots ⟨.inl root.val, root.property⟩)

def pad (roots : Presentation model) (state : (r : roots.Root) → roots.RootValue r) :
    (r : roots.Root ⊕ EdgeRoot bidirected) → roots.PaddedRootValue r
  | .inl root => state root
  | .inr _ => ()

def forgetPadding (roots : Presentation model) :
    ((r : roots.Root ⊕ EdgeRoot bidirected) → roots.PaddedRootValue r) ≃
    ((r : roots.Root) → roots.RootValue r) where
  toFun state root := state (.inl root)
  invFun := roots.pad
  left_inv state := by
    funext root
    cases root <;> rfl
  right_inv _ := rfl

theorem padded_mechanism_eq (roots : Presentation model)
    (state : (r : roots.Root ⊕ EdgeRoot bidirected) → roots.PaddedRootValue r)
    (x : V) (parents : ParentValues Value graph x) :
    roots.paddedSCM.toModel.mechanism x state parents =
      model.mechanism.toModel.mechanism x (roots.encode (roots.forgetPadding state)) parents :=
  (congrFun (roots.reads (roots.forgetPadding state) x) parents).symm

theorem padded_term_eq (roots : Presentation model)
    (state : (r : roots.Root ⊕ EdgeRoot bidirected) → roots.PaddedRootValue r)
    {x : V} (term : Term Value graph x) :
    term.eval roots.paddedSCM.toModel state =
      term.eval model.mechanism.toModel (roots.encode (roots.forgetPadding state)) := by
  induction term with
  | constant => rfl
  | mechanism x args ih =>
    simp only [Term.eval, roots.padded_mechanism_eq]
    apply congrArg (model.mechanism.toModel.mechanism x (roots.encode (roots.forgetPadding state)))
    funext p edge
    exact ih p edge

theorem padded_hard_eq (roots : Presentation model)
    (state : (r : roots.Root ⊕ EdgeRoot bidirected) → roots.PaddedRootValue r)
    (hard : HardIntervention Value) (x : V) :
    runHard roots.paddedSCM.toModel state hard x =
      runHard model.mechanism.toModel (roots.encode (roots.forgetPadding state)) hard x := by
  rw [runHard.eq_def roots.paddedSCM.toModel state hard x,
    runHard.eq_def model.mechanism.toModel (roots.encode (roots.forgetPadding state)) hard x]
  cases hard x with
  | some value => rfl
  | none =>
    rw [padded_mechanism_eq]
    apply congrArg (model.mechanism.toModel.mechanism x (roots.encode (roots.forgetPadding state)))
    funext p edge
    exact padded_hard_eq roots state hard p
termination_by graph.rank x
decreasing_by exact graph.parentBefore edge

private theorem all_observed_route {x y : V} (route : HiddenRoute graph (fun _ => True) x y) :
    x = y := by
  cases route with
  | here => rfl
  | prepend _ hidden _ => exact (hidden trivial).elim

private theorem padded_scope_iff (roots : Presentation model)
    (r : roots.Root ⊕ EdgeRoot bidirected) (x : V) :
    ProjectedRoot roots.paddedSCM (fun _ => True) r ⟨x, trivial⟩ ↔ roots.paddedScope r x := by
  constructor
  · rintro ⟨cursor, route, uses⟩
    have same : cursor = x := all_observed_route route
    exact same ▸ uses
  · intro uses
    exact ⟨x, .here x, uses⟩

private theorem padded_clique (roots : Presentation model)
    (symmetric : ∀ x y, bidirected x y → bidirected y x) :
    ∀ r x y, x ≠ y → roots.paddedScope r x → roots.paddedScope r y → bidirected x y := by
  intro r x y different left right
  cases r with
  | inl r => exact roots.clique r x y different left right
  | inr edge =>
    rcases left with leftX | leftY <;> rcases right with rightX | rightY
    · exact (different (leftX.trans rightX.symm)).elim
    · exact leftX.symm ▸ rightY.symm ▸ edge.property
    · exact leftY.symm ▸ rightX.symm ▸ symmetric _ _ edge.property
    · exact (different (leftY.trans rightY.symm)).elim

/-- Exact projection on the original variable labels. An unused singleton
state supplies every permitted bidirected edge absent from the active roots. -/
theorem padded_projection (roots : Presentation model)
    (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (loopless : ∀ x, ¬ bidirected x x) (x y : V) :
    let projection := ordinaryProjection roots.paddedSCM (fun _ => True)
    let a : Observed (fun (_ : V) => True) := ⟨x, trivial⟩
    let b : Observed (fun (_ : V) => True) := ⟨y, trivial⟩
    (projection.directed a b ↔ graph.parent x y) ∧ (projection.bidirected a b ↔ bidirected x y) := by
  dsimp only
  constructor
  · constructor
    · rintro ⟨cursor, route, edge⟩
      have same : cursor = y := all_observed_route route
      exact same ▸ edge
    · intro edge
      exact ⟨y, .here y, edge⟩
  · constructor
    · rintro ⟨different, common, left, right, hidden, first, last, _⟩
      cases common with
      | inl v => exact (hidden trivial).elim
      | inr r =>
        have xDifferent : x ≠ y := fun equal => different (Subtype.ext equal)
        have hasScope (z : V) (route : HiddenRoute (promotedGraph roots.paddedSCM)
            (promotedVisible (fun _ => True)) (.inr r) (.inl z)) := (roots.padded_scope_iff r z).mp
          ((projected_root_iff_promoted_route roots.paddedSCM (fun _ => True) r ⟨z, trivial⟩).mpr route)
        exact roots.padded_clique symmetric r x y xDifferent (hasScope x first.route) (hasScope y last.route)
    · intro edge
      have different : x ≠ y := fun equal => loopless x (equal.symm ▸ edge)
      let r : roots.Root ⊕ EdgeRoot bidirected := .inr ⟨(x, y), edge⟩
      exact shared_root_gives_simple_fork roots.paddedSCM (fun _ => True) r
        (fun eq => different (congrArg Subtype.val eq))
        ((roots.padded_scope_iff r x).mpr (Or.inl rfl))
        ((roots.padded_scope_iff r y).mpr (Or.inr rfl))

end Presentation
end CtfLean.CliqueRootRecording
