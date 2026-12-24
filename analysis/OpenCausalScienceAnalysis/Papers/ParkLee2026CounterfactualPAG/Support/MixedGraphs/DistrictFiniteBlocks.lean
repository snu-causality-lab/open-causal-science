import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicKernelPath
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IdentifyTrace
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CompleteMomentLabels
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SingletonDistrictConsistency

/-! Transfer an actual term DAG district to the connected finite block
needed for its cumulant, and exclude singleton conflicts. -/

namespace CtfLean.DistrictFiniteBlocks

open WorldTerms IntrinsicKernelPath IntrinsicSinks CompleteMomentLabels
open TermDAGEvaluation SingletonDistrictConsistency

variable {V : Type} [Fintype V] [DecidableEq V]
variable {graph : WorldTerms.Graph V} {bidirected : V → V → Prop}
variable {retained target : V → Prop}

omit [Fintype V] in
private theorem walkGivesPath {x y : V} {block : Finset V}
    (inBlock : ∀ v, target v ↔ v ∈ block)
    (symmetric : ∀ a b, bidirected a b → bidirected b a)
    (walk : Walk (biEdge (ambient graph bidirected) target) x y) :
    PathIn bidirected block x y := by
  induction walk with
  | refl => exact .stay
  | @tail a b _ step path =>
    by_cases same : a = b
    · subst b
      exact path
    · have direct : bidirected a b := step.2.2.elim id (symmetric b a)
      exact .forward ⟨(a, b), (inBlock a).mp step.1,
        (inBlock b).mp step.2.1, same, direct⟩ path

/-- The vertex set of a district is a nonempty bidirected-connected finite
block contained in the retained variables. -/
theorem district_as_connected_finset
    (symmetric : ∀ a b, bidirected a b → bidirected b a)
    (district : District (ambient graph bidirected) retained target) :
    ∃ block : Block (Connected bidirected),
      (∀ v, target v ↔ v ∈ block.val) ∧ (∀ v ∈ block.val, retained v) := by
  classical
  let block : Finset V := Finset.univ.filter target
  have members (v : V) : target v ↔ v ∈ block := by simp [block]
  have self := IdentifyTrace.district_induces_district district
  obtain ⟨start, started, fromStart⟩ := self
  have connected : Connected bidirected block := by
    refine ⟨⟨start, (members start).mp started⟩, ?_⟩
    intro a b aMember bMember
    have toA := ((fromStart a).mp ((members a).mpr aMember)).2
    have toB := ((fromStart b).mp ((members b).mpr bMember)).2
    have back := toA.reverse (by
      intro x y edge
      exact ⟨edge.2.1, edge.1, edge.2.2.symm⟩)
    exact walkGivesPath members symmetric (back.trans toB)
  obtain ⟨_, _, inDistrict⟩ := district
  exact ⟨⟨block, connected⟩, members, fun v member => ((inDistrict v).mp ((members v).mpr member)).1⟩

omit [Fintype V] [DecidableEq V] in
/-- Conflicting symbolic guards in a district require at least two nodes. -/
theorem inconsistent_block_card {Value : V → Type} (dag : TermDAG Value graph retained)
    (block : Block (Connected bidirected))
    (inconsistent : ¬ SymbolicallyConsistent dag (· ∈ block.val)) :
    1 < block.val.card := by
  apply Classical.byContradiction
  intro small
  have positive := Finset.card_pos.mpr block.property.1
  have singleton : block.val.card = 1 := by omega
  obtain ⟨v, equal⟩ := Finset.card_eq_one.mp singleton
  apply inconsistent
  rw [equal]
  have predicate : (fun x => x ∈ ({v} : Finset V)) = fun x => x = v :=
    funext fun _ => propext Finset.mem_singleton
  rw [predicate]
  exact singleton_symbolically_consistent dag v

#print axioms district_as_connected_finset
#print axioms inconsistent_block_card

end CtfLean.DistrictFiniteBlocks
