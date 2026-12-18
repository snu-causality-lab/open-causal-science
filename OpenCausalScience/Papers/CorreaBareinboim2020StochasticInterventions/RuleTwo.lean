module
public import OpenCausalScience.Graph.DirectedMixedGraph
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Papers.Pearl1995.RuleTwo

/-! Correa and Bareinboim (AAAI 2020), Theorem 1 Rule 2. Test both
regime graphs after removing the outgoing directed arrows of the
observed targets whose strategies change. The conditional probability
identity is proved separately for finite response models under the
two supported independence conditions and a common set-regime law.

Source: https://doi.org/10.1609/AAAI.V34I06.6567 -/

namespace OpenCausalScience.Papers.CorreaBareinboim2020StochasticInterventions.RuleTwo

@[expose] public section

open MixedGraph

structure Diagram (n : Nat) where
  directed : List (Fin n × Fin n)
  bidirected : List (Fin n × Fin n)

def Diagram.cutOutgoing {n : Nat} (regime : Diagram n) (targets : Fin n → Bool) :
    MixedGraph n :=
  ofArcs (regime.directed.filter fun arc => !targets arc.1) regime.bidirected

theorem cut_outgoing_directed {n : Nat} (regime : Diagram n) (targets : Fin n → Bool)
    (u v : Fin n) :
    (regime.cutOutgoing targets).edge u false v true =
      ((ofArcs regime.directed regime.bidirected).edge u false v true && !targets u) := by
  apply Bool.eq_iff_iff.mpr
  simp [Diagram.cutOutgoing, ofArcs, graphEdge, List.contains_eq_mem, Bool.and_eq_true,
    and_assoc]

theorem cut_preserves_bidirected {n : Nat} (regime : Diagram n) (targets : Fin n → Bool)
    (u v : Fin n) :
    (regime.cutOutgoing targets).edge u true v true =
      (ofArcs regime.directed regime.bidirected).edge u true v true := rfl

def ruleTwoChecks {n : Nat} (before after : Diagram n) (outcome targets conditioning : Fin n → Bool) :
    Bool × Bool :=
  ((before.cutOutgoing targets).mSeparated outcome targets conditioning,
    (after.cutOutgoing targets).mSeparated outcome targets conditioning)

theorem rule_two_checks_iff {n : Nat} (before after : Diagram n)
    (outcome targets conditioning : Fin n → Bool) :
    ruleTwoChecks before after outcome targets conditioning = (true, true) ↔
      ¬(before.cutOutgoing targets).WalkConnected outcome targets conditioning ∧
      ¬(after.cutOutgoing targets).WalkConnected outcome targets conditioning := by
  simp only [ruleTwoChecks, Prod.mk.injEq, m_separated_iff_no_walk]

open Pearl1995.RuleTwo (Model)

/-- Exchange with a common controlled response law in two regimes. If a
compatible finite SCM is used, forcing the changed targets to z makes
the mechanisms for all other variables agree across the two regimes. -/
theorem supported_regime_exchange {Ω Z Y W : Type} [DecidableEq Z] [DecidableEq Y]
    [DecidableEq W] (before after : Model Ω Z Y W) (z : Z) (y : Y) (w : W)
    (commonJoint : before.setJointMass z y w = after.setJointMass z y w)
    (commonGiven : before.setCovariateMass z w = after.setCovariateMass z w)
    (beforeObserved : 0 < before.observationalCovariateMass z w)
    (afterObserved : 0 < after.observationalCovariateMass z w)
    (controlled : 0 < before.setCovariateMass z w)
    (beforeIndependent : before.independentAt z y w)
    (afterIndependent : after.independentAt z y w) :
    before.observationalJointMass z y w / before.observationalCovariateMass z w =
      after.observationalJointMass z y w / after.observationalCovariateMass z w := by
  have first := before.supported_action_observation_exchange z y w
    beforeObserved controlled beforeIndependent
  have second := after.supported_action_observation_exchange z y w
    afterObserved (commonGiven ▸ controlled) afterIndependent
  rw [commonJoint, commonGiven] at first
  exact first.symm.trans second

/-- A common exogenous law and the same responses under the controlled
setting give the two shared masses used in the exchange. -/
theorem supported_regime_exchange_of_shared_responses
    {Ω Z Y W : Type} [DecidableEq Z] [DecidableEq Y] [DecidableEq W]
    (before after : Model Ω Z Y W) (z : Z) (y : Y) (w : W)
    (sameAtoms : before.atoms = after.atoms) (sameWeights : before.weight = after.weight)
    (sameResponse : before.respond z = after.respond z)
    (beforeObserved : 0 < before.observationalCovariateMass z w)
    (afterObserved : 0 < after.observationalCovariateMass z w)
    (controlled : 0 < before.setCovariateMass z w)
    (beforeIndependent : before.independentAt z y w)
    (afterIndependent : after.independentAt z y w) :
    before.observationalJointMass z y w / before.observationalCovariateMass z w =
      after.observationalJointMass z y w / after.observationalCovariateMass z w := by
  refine supported_regime_exchange before after z y w ?_ ?_ beforeObserved afterObserved
    controlled beforeIndependent afterIndependent
  · unfold Model.setJointMass Model.mass
    rw [sameAtoms, sameWeights, sameResponse]
  · unfold Model.setCovariateMass Model.mass
    rw [sameAtoms, sameWeights, sameResponse]

/-- Figure 3 uses R, W, X, Z, Y, σ_X and σ_Z, in that order. An
unshown regime indicator is kept as an isolated vertex. -/
def figureThreeTarget : Diagram 7 where
  directed := [(0, 2), (2, 3), (3, 4), (5, 2)]
  bidirected := [(0, 1), (0, 4), (1, 3)]

def figureThreeTargetWithAtomic : Diagram 7 where
  directed := [(0, 2), (3, 4), (5, 2), (6, 3)]
  bidirected := [(0, 1), (0, 4)]

def figureThreeAtomic : Diagram 7 where
  directed := [(0, 2), (1, 2), (3, 4), (6, 3)]
  bidirected := [(0, 1), (0, 4), (2, 4)]

def figureThreeSurrogate : Diagram 7 where
  directed := [(0, 2), (1, 2), (2, 3), (3, 4), (6, 3)]
  bidirected := [(0, 1), (0, 4), (2, 4)]

/-- Figure 3 and Equation (16). -/
theorem figure_three_target_rule_two :
    ruleTwoChecks figureThreeTarget figureThreeTargetWithAtomic
      (vertices [4]) (vertices [3]) (vertices [0]) = (true, true) := by
  cbv

/-- The Rule 2 step comparing the atomic and surrogate experiments used
in the first factor of Equation (18). -/
theorem figure_three_surrogate_rule_two :
    ruleTwoChecks figureThreeAtomic figureThreeSurrogate
      (vertices [4]) (vertices [3]) (vertices [0, 2]) = (true, true) := by
  cbv

/-- When X is removed from the conditioning set of the last check,
the atomic graph still passes, but the surrogate graph has Z ← X ↔ Y. -/
theorem figure_three_surrogate_requires_both_checks :
    ruleTwoChecks figureThreeAtomic figureThreeSurrogate
      (vertices [4]) (vertices [3]) (vertices [0]) = (true, false) := by
  cbv

end
end OpenCausalScience.Papers.CorreaBareinboim2020StochasticInterventions.RuleTwo
