import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootFullDAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootProjectionMass

/-! Hard and natural worlds preserve the original joint event law in the
full ranked DAG, including models witnessing nonidentification. -/

namespace CtfLean.CliqueRootRecording.Presentation

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization HiddenElimination

variable {V : Type} {Value : V → Type} {graph : Graph V} {bidirected : V → V → Prop}
variable {model : PositiveModel Value graph bidirected}

def fullPlan (roots : Presentation model) {n : Nat} (plan : WorldPlan Value n) :
    WorldPlan roots.FullValue n :=
  fun world vertex => match vertex with
  | .inl x => match plan world x with
    | .unassigned => .unassigned
    | .hard a => .hard a
    | .natural source earlier => .natural source earlier
  | .inr _ => .unassigned

def fullAtom (roots : Presentation model) {n : Nat} (atom : WorldAtom Value n) :
    WorldAtom roots.FullValue n :=
  ⟨atom.world, .inl atom.var, atom.value⟩

theorem full_world_observed (roots : Presentation model) (state : RootState roots.PaddedRootValue)
    {n : Nat} (plan : WorldPlan Value n) (world : Fin n) (x : V) :
    runWorld (runHard roots.fullModel state) (roots.fullPlan plan) world (.inl x) =
      runWorld (runHard roots.paddedSCM.toModel state) plan world x := by
  rw [runWorld.eq_def (runHard roots.fullModel state) (roots.fullPlan plan) world,
    runWorld.eq_def (runHard roots.paddedSCM.toModel state) plan world]
  have resolved :
      resolveWorld (roots.fullPlan plan) world
        (fun source _ => runWorld (runHard roots.fullModel state) (roots.fullPlan plan) source) =
      roots.fullHard (resolveWorld plan world
        (fun source _ => runWorld (runHard roots.paddedSCM.toModel state) plan source)) := by
    funext vertex
    cases vertex with
    | inr _ => rfl
    | inl v =>
      simp only [resolveWorld, fullPlan, fullHard]
      cases plan world v with
      | unassigned => rfl
      | hard _ => rfl
      | natural source earlier =>
        exact congrArg some (full_world_observed roots state plan source v)
  rw [resolved, full_hard_observed]
termination_by world.val
decreasing_by exact earlier

theorem full_world_event_iff (roots : Presentation model) (state : RootState roots.PaddedRootValue)
    {n : Nat} (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) :
    worldEventHolds (runWorld (runHard roots.fullModel state) (roots.fullPlan plan)) (atoms.map roots.fullAtom) ↔
      worldEventHolds (runWorld (runHard roots.paddedSCM.toModel state) plan) atoms := by
  constructor
  · intro accepted atom member
    have acceptedFull := accepted (roots.fullAtom atom) (List.mem_map.mpr ⟨atom, member, rfl⟩)
    exact (roots.full_world_observed state plan atom.world atom.var).symm.trans acceptedFull
  · intro accepted atom member
    obtain ⟨old, listed, rfl⟩ := List.mem_map.mp member
    exact (roots.full_world_observed state plan old.world old.var).trans (accepted old listed)

variable [Fintype V] [DecidableEq V]

theorem full_world_event_probability_eq (roots : Presentation model)
    {n : Nat} (plan : WorldPlan Value n) (atoms : List (WorldAtom Value n)) :
    mass roots.paddedLaw (fun state => worldEventHolds
        (runWorld (runHard roots.fullModel state) (roots.fullPlan plan)) (atoms.map roots.fullAtom)) =
      mass model.law (fun state => worldEventHolds (runWorld (runHard model.mechanism.toModel state) plan) atoms) := by
  let compiled := atoms.map (compileAtom graph plan)
  have padded : (fun state => worldEventHolds
        (runWorld (runHard roots.fullModel state) (roots.fullPlan plan)) (atoms.map roots.fullAtom)) =
      fun state => termEventHolds roots.paddedSCM.toModel state compiled :=
    funext fun state => propext ((roots.full_world_event_iff state plan atoms).trans
      (compiled_event_iff roots.paddedSCM.toModel state plan atoms).symm)
  have original : (fun state => worldEventHolds (runWorld (runHard model.mechanism.toModel state) plan) atoms) =
      fun state => termEventHolds model.mechanism.toModel state compiled :=
    funext fun state => propext (compiled_event_iff model.mechanism.toModel state plan atoms).symm
  rw [padded, original]
  exact roots.padded_term_probability_eq compiled

#print axioms full_world_observed
#print axioms full_world_event_probability_eq

end CtfLean.CliqueRootRecording.Presentation
