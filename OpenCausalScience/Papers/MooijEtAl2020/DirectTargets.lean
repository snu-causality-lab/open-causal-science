module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Papers.WangQinZhou2023.LocalBackgroundKnowledge
public import OpenCausalScience.Papers.Zhang2008CausalReasoning.Visibility

/-! # Direct intervention targets under JCI123

Mooij, Magliacane and Claassen (2020), Proposition 42 and Figure 44.
The two readouts are proved from the FCI-JCI123 representation facts
and the explicit inducing-walk premise from Lemma 41.

Source: https://www.jmlr.org/papers/volume21/17-123/17-123.pdf#page=99
-/

namespace OpenCausalScience.Papers.MooijEtAl2020.DirectTargets

open MixedGraph
open WangQinZhou2023.LocalBackgroundKnowledge (PMG)
open Zhang2008CausalReasoning.Visibility

@[expose] public section

variable {n : Nat}

def Directed (P : PMG n) (u v : Fin n) : Prop :=
  P.markAt u v = some .tail ∧ P.markAt v u = some .arrow

def PossibleArrow (P : PMG n) (u v : Fin n) : Prop :=
  Directed P u v ∨
    (P.markAt u v = some .circle ∧
      (P.markAt v u = some .circle ∨ P.markAt v u = some .arrow))

/-- The projection and representation premises for Proposition 42.
The indirect-witness premise isolates the graphical step in Lemma 41:
an indirect context arrow gives a system intermediary with an inducing
walk entering it. -/
structure ReadoutFacts (G M : MixedGraph n) (P : PMG n) (latent : Fin n → Bool)
    (system : Fin n → Bool) (visibleIfDirected : Fin n → Fin n → Prop) : Prop where
  projection : ProjectionFacts G M latent
  structuralAdjacency : ∀ {k i}, G.edge k false i true = true → (P.markAt k i).isSome = true
  projectContext : ∀ {k i}, Directed P k i → M.edge k false i true = true
  contextArrowFixed : ∀ {k j}, system j = true → M.edge k false j true = true → Directed P k j
  systemArrowPossible : ∀ {j i}, system j = true → M.edge j false i true = true → PossibleArrow P j i
  visibilityTransfers : ∀ {j i}, M.edge j false i true = true → visibleIfDirected j i → Visible M j i
  indirectWitness : ∀ {k i}, M.edge k false i true = true → G.edge k false i true = false →
    ∃ j last, system j = true ∧ M.edge k false j true = true ∧ M.edge j false i true = true ∧
      InducingWalk G latent j i true last

theorem nonadjacent_context_is_not_direct {G M : MixedGraph n} {P : PMG n}
    {latent system : Fin n → Bool} {visibleIfDirected : Fin n → Fin n → Prop}
    (facts : ReadoutFacts G M P latent system visibleIfDirected) {k i : Fin n}
    (absent : P.markAt k i = none) : G.edge k false i true = false := by
  apply Bool.eq_false_iff.mpr
  intro edge
  have present := facts.structuralAdjacency edge
  simp [absent] at present

theorem visible_intermediaries_imply_direct_target {G M : MixedGraph n} {P : PMG n}
    {latent system : Fin n → Bool} {visibleIfDirected : Fin n → Fin n → Prop}
    (facts : ReadoutFacts G M P latent system visibleIfDirected) {k i : Fin n}
    (contextArrow : Directed P k i)
    (test : ∀ j, system j = true → Directed P k j → PossibleArrow P j i → visibleIfDirected j i) :
    G.edge k false i true = true := by
  by_cases edge : G.edge k false i true = true
  · exact edge
  · have projectionArrow := facts.projectContext contextArrow
    obtain ⟨j, _, isSystem, fromContext, toTarget, witness⟩ :=
      facts.indirectWitness projectionArrow (Bool.eq_false_iff.mpr edge)
    have visible := facts.visibilityTransfers toTarget
      (test j isSystem (facts.contextArrowFixed isSystem fromContext)
        (facts.systemArrowPossible isSystem toTarget))
    exact False.elim (visible_edge_excludes_inducing_walk_into_source facts.projection visible witness)

namespace Figure44

/-- The labels C, X₁, X₂ have indices 0, 1, 2. -/
def structural : MixedGraph 3 := .ofArcs [(0, 1), (1, 2)] [(1, 2)]
def projected : MixedGraph 3 := .ofArcs [(0, 1), (0, 2), (1, 2)] []

def dpag : PMG 3 where
  markAt a b := match a.val, b.val with
    | 0, 1 | 0, 2 => some .tail
    | 1, 0 | 2, 0 => some .arrow
    | 1, 2 | 2, 1 => some .circle
    | _, _ => none
  loop_free := by decide
  same_adjacencies := by decide

theorem context_arrow_is_indirect :
    Directed dpag 0 2 ∧ projected.edge 0 false 2 true = true ∧
    structural.edge 0 false 2 true = false ∧
    InducingWalk structural (fun _ => false) 0 2 false true := by
  refine ⟨⟨rfl, rfl⟩, rfl, rfl, (1, true), rfl, ?_⟩
  apply Reach.extend (Reach.refl (1, true))
  exact ⟨true, rfl, Or.inr (.extend (.refl 1) rfl)⟩

theorem intermediary_blocks_the_positive_readout :
    PossibleArrow dpag 1 2 ∧ ¬ Visible projected 1 2 := by
  refine ⟨.inr ⟨rfl, .inl rfl⟩, ?_⟩
  rintro ⟨_, witness, _, _, different, noAdjacent, _, _, _⟩
  have every : ∀ v : Fin 3, v ≠ 2 → ∃ a b : Bool, projected.edge v a 2 b = true := by
    decide +kernel
  obtain ⟨a, b, edge⟩ := every witness different
  exact Bool.noConfusion ((noAdjacent a b).symm.trans edge)

end Figure44
end
end OpenCausalScience.Papers.MooijEtAl2020.DirectTargets
