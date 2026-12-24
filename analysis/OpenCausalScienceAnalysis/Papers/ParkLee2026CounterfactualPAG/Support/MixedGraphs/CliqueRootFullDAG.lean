import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootProjection

/-! The root presentation is a ranked full DAG realization with
deterministic observed equations and primitive root coordinates. -/

namespace CtfLean.CliqueRootRecording.Presentation

open WorldTerms HiddenElimination

variable {V : Type} {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable {model : PositiveModel Value graph bidirected}

abbrev FullVertex (roots : Presentation model) := V ⊕ (roots.Root ⊕ EdgeRoot bidirected)

abbrev FullValue (roots : Presentation model) : roots.FullVertex → Type
  | .inl x => Value x
  | .inr root => roots.PaddedRootValue root

def fullModel (roots : Presentation model) :
    Model roots.FullValue (RootState roots.PaddedRootValue) (promotedGraph roots.paddedSCM) where
  mechanism vertex state parents :=
    match vertex with
    | .inl x => roots.paddedSCM.mechanism x (fun r => parents (.inr r.val) r.property)
      (fun p edge => parents (.inl p) edge)
    | .inr r => state r

def fullHard (roots : Presentation model) (hard : HardIntervention Value) :
    HardIntervention roots.FullValue
  | .inl x => hard x
  | .inr _ => none

theorem full_hard_root (roots : Presentation model) (state : RootState roots.PaddedRootValue)
    (hard : HardIntervention Value) (r : roots.Root ⊕ EdgeRoot bidirected) :
    runHard roots.fullModel state (roots.fullHard hard) (.inr r) = state r := by
  rw [runHard.eq_def]
  rfl

theorem full_hard_observed (roots : Presentation model) (state : RootState roots.PaddedRootValue)
    (hard : HardIntervention Value) (x : V) :
    runHard roots.fullModel state (roots.fullHard hard) (.inl x) =
      runHard roots.paddedSCM.toModel state hard x := by
  rw [runHard.eq_def roots.fullModel state (roots.fullHard hard) (.inl x),
    runHard.eq_def roots.paddedSCM.toModel state hard x]
  simp only [fullHard]
  cases hard x with
  | some _ => rfl
  | none =>
    simp only [fullModel, RootSCM.toModel]
    change roots.paddedSCM.mechanism x
      (fun r => runHard roots.fullModel state (roots.fullHard hard) (.inr r.val))
      (fun p _ => runHard roots.fullModel state (roots.fullHard hard) (.inl p)) =
      roots.paddedSCM.mechanism x (fun r => state r.val)
        (fun p _ => runHard roots.paddedSCM.toModel state hard p)
    simp only [full_hard_root]
    apply congrArg (roots.paddedSCM.mechanism x (fun r => state r.val))
    funext p edge
    exact full_hard_observed roots state hard p
termination_by graph.rank x
decreasing_by exact graph.parentBefore edge

#print axioms full_hard_root
#print axioms full_hard_observed

end CtfLean.CliqueRootRecording.Presentation
