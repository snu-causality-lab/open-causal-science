import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.HiddenElimination
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.FullDagRouting

/-!
Construct the routing data directly from ordinary directed-projection
paths and a hidden-interior fork witness for each bidirected edge. The
directed path relation is the one used in the shared CTF Lean development.
-/

namespace NPAdjustment.FullDagRouting

open CtfLean.WorldTerms
open CtfLean.HiddenElimination

variable {Full Root : Type} {vis : Full → Prop} {g : Graph Full}

/-- A received token at the start of a hidden suffix can be relayed through
the suffix. The endpoint may be observed; every strict predecessor in the
suffix is hidden. -/
theorem follows_hidden_suffix {s x z : Full} (h : HiddenRoute g vis x z) :
    Arrives g vis s x → Arrives g vis s z := by
  induction h with
  | here => exact id
  | prepend edge hidden _ ih =>
      rintro ⟨p, incoming, startReach⟩
      exact ih ⟨_, edge, .extend startReach incoming hidden⟩

theorem directed_arrives {p x : Obs vis} (h : ObservedParent g vis p x) :
    Arrives g vis p.val x.val := by
  obtain ⟨cursor, suffix, incoming⟩ := h
  exact follows_hidden_suffix suffix ⟨p.val, incoming, .origin⟩

theorem apex_arrives {s x : Full} (hidden : ¬ vis s) (visible : vis x)
    (h : HiddenRoute g vis s x) : Arrives g vis s x := by
  cases h with
  | here => exact (hidden visible).elim
  | prepend edge _ suffix =>
      exact follows_hidden_suffix suffix ⟨_, edge, .origin⟩

/-- Ordinary projection witnesses for the canonical bidirected-edge roots.
For a bidirected edge its two endpoint arms leave a common hidden apex.
Requiring internally disjoint arms would only strengthen the assumptions. -/
structure BidirectedWitnesses (g : Graph Full) (vis : Full → Prop) (Root : Type) where
  left : Root → Obs vis
  right : Root → Obs vis
  fork : ∀ r, ∃ s, ¬ vis s ∧
    HiddenRoute g vis s (left r).val ∧ HiddenRoute g vis s (right r).val

/-- Choose one apex per root; simultaneous paths may share any allowed hidden vertex. -/
noncomputable def projectionRoutes (w : BidirectedWitnesses g vis Root) :
    Routes g vis Root where
  directed := ObservedParent g vis
  shared r x := x = w.left r ∨ x = w.right r
  apex r := Classical.choose (w.fork r)
  apex_hidden r := (Classical.choose_spec (w.fork r)).1
  directed_route := directed_arrives
  shared_route := by
    intro r x h
    have witness := Classical.choose_spec (w.fork r)
    rcases h with left | right
    · subst x
      exact apex_arrives witness.1 (w.left r).property witness.2.1
    · subst x
      exact apex_arrives witness.1 (w.right r).property witness.2.2

variable {Value Noise : Full → Type} {RootValue : Root → Type}

/-- In particular, the full model constructed directly from projection
witnesses has the same observed response for every observed hard intervention. -/
theorem projection_realization_hard (w : BidirectedWitnesses g vis Root)
    (m : Canonical (projectionRoutes w) Value Noise RootValue)
    (state : CanonicalState vis Noise RootValue)
    (hard : HardIntervention (fun x : Obs vis => Value x.val)) :
    observedOutput m (groupNoise (projectionRoutes w) state) hard =
      runHard m.toModel state hard :=
  funext (preserves_observed_hard m state hard)

#print axioms projectionRoutes
#print axioms projection_realization_hard

end NPAdjustment.FullDagRouting
