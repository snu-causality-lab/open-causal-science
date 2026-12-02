module
public import OpenCausalScience.Graph.SigmaSeparation
public import OpenCausalScience.Probability.FiniteSummation

/-! # Local causal discovery on three variables

The graphical implication in Mooij, Magliacane and Claassen (2020),
Proposition 16 and Figure 12. The active-walk condition uses Definition 7.
Source: https://jmlr.org/papers/v21/17-123.html
-/

namespace OpenCausalScience.Papers.MooijEtAl2020.JointCausalInference

open MixedGraph
open Probability.FiniteSummation

@[expose] public section

variable {n : Nat}

private theorem directly_connected (G : MixedGraph n) (conditioning : Fin n → Bool)
    {u v : Fin n} {a b : Bool} (left : conditioning u = false)
    (right : conditioning v = false) (edge : G.edge u a v b = true) :
    G.SigmaWalkConnected (· == u) (· == v) conditioning :=
  .inr ⟨(u, v, b), (u, v, b), ⟨beq_self_eq_true _, a, edge⟩, .refl _,
    left, beq_self_eq_true _, right⟩

private theorem first_edge {G : MixedGraph n} {u v : Fin n}
    {conditioning : Fin n → Bool} (distinct : u ≠ v)
    (connected : G.SigmaWalkConnected (· == u) (· == v) conditioning) :
    ∃ w a b, G.edge u a w b = true := by
  rcases connected with ⟨_, starts, ends, _⟩ | ⟨first, _, ⟨starts, a, edge⟩, _, _, _, _⟩
  · exact False.elim (distinct ((eq_of_beq starts).symm.trans (eq_of_beq ends)))
  · exact ⟨first.2.1, a, first.2.2, eq_of_beq starts ▸ edge⟩

private theorem last_arrival_edge {G : MixedGraph n} {conditioning : Fin n → Bool}
    {first last : SigmaArrival n}
    (start : ∃ a, G.edge first.1 a first.2.1 first.2.2 = true)
    (walk : Reach (G.SigmaStep conditioning) first last) :
    ∃ a, G.edge last.1 a last.2.1 last.2.2 = true := by
  induction walk with
  | refl => exact start
  | extend _ step _ =>
    obtain ⟨same, outgoing, edge, _⟩ := step
    exact ⟨outgoing, same.symm ▸ edge⟩

private theorem last_edge {G : MixedGraph n} {u v : Fin n}
    {conditioning : Fin n → Bool} (distinct : u ≠ v)
    (connected : G.SigmaWalkConnected (· == u) (· == v) conditioning) :
    ∃ w a b, G.edge w a v b = true := by
  rcases connected with ⟨_, starts, ends, _⟩ | ⟨_, last, ⟨_, start⟩, walk, _, ends, _⟩
  · exact False.elim (distinct ((eq_of_beq starts).symm.trans (eq_of_beq ends)))
  · obtain ⟨a, edge⟩ := last_arrival_edge start walk
    exact ⟨last.1, a, last.2.2, eq_of_beq ends ▸ edge⟩

private theorem fin_three (v : Fin 3) : v = 0 ∨ v = 1 ∨ v = 2 := by
  have range : v.val < 3 := v.isLt
  by_cases zero : v.val = 0
  · exact Or.inl (Fin.ext zero)
  by_cases one : v.val = 1
  · exact Or.inr (Or.inl (Fin.ext one))
  · exact Or.inr (Or.inr (Fin.ext (by change v.val = 2; omega)))

/-- X₂ is the sole conditioning vertex in the third LCD premise. -/
def lcdConditioning (v : Fin 3) : Bool := v == 1

/-- The edges common to the three DMGs, and the two optional first-pair
edges of which at least one is required. Vertices 0, 1, 2 denote X₁, X₂, X₃. -/
structure LCDGraph (G : MixedGraph 3) : Prop where
  firstPair : G.edge 0 false 1 true = true ∨ G.edge 0 true 1 true = true
  noReverseFirst : G.edge 0 true 1 false = false
  noOuter : ∀ a b, G.edge 0 a 2 b = false
  forward : G.edge 1 false 2 true = true
  noHeadAtMiddle : ∀ b, G.edge 1 true 2 b = false

/-- Proposition 16's graph classification from the three σ-separation queries
and JCI's non-ancestry background information. -/
theorem lcd_figure12 (G : MixedGraph 3)
    (noUndirected : ∀ u v, G.edge u false v false = false)
    (nonAncestor : ¬ G.directedAncestor 1 0)
    (firstConnected : G.SigmaWalkConnected (· == 0) (· == 1) (fun _ => false))
    (secondConnected : G.SigmaWalkConnected (· == 1) (· == 2) (fun _ => false))
    (outerSeparated : ¬ G.SigmaWalkConnected (· == 0) (· == 2) lcdConditioning) :
    LCDGraph G := by
  have noOuter : ∀ a b, G.edge 0 a 2 b = false := by
    intro a b
    cases edge : G.edge 0 a 2 b
    · rfl
    · exact False.elim (outerSeparated (directly_connected G lcdConditioning rfl rfl edge))
  have noReverseFirst : G.edge 0 true 1 false = false := by
    cases reverseEdge : G.edge 0 true 1 false
    · rfl
    · have reverse : G.edge 1 false 0 true = true := (G.symmetric 0 true 1 false).symm.trans reverseEdge
      exact False.elim (nonAncestor (.parent reverse (.conditioned rfl)))
  have firstPair : ∃ a, G.edge 0 a 1 true = true := by
    obtain ⟨w, a, b, edge⟩ := first_edge (by decide) firstConnected
    rcases fin_three w with same | same | same
    · exact False.elim (Bool.false_ne_true ((G.loop_free 0 a b).symm.trans (same ▸ edge)))
    · subst w
      cases b
      · cases a
        · exact False.elim (Bool.false_ne_true ((noUndirected 0 1).symm.trans edge))
        · exact False.elim (Bool.false_ne_true (noReverseFirst.symm.trans edge))
      · exact ⟨a, edge⟩
    · exact False.elim (Bool.false_ne_true ((noOuter a b).symm.trans (same ▸ edge)))
  have noHeadAtMiddle : ∀ b, G.edge 1 true 2 b = false := by
    intro b
    cases secondEdge : G.edge 1 true 2 b
    · rfl
    · obtain ⟨a, firstEdge⟩ := firstPair
      have turn : G.SigmaStep lcdConditioning (0, 1, true) (1, 2, b) :=
        ⟨rfl, true, secondEdge, .conditioned rfl⟩
      exact False.elim (outerSeparated
        (.inr ⟨(0, 1, true), (1, 2, b), ⟨rfl, a, firstEdge⟩,
          .extend (.refl _) turn, rfl, rfl, rfl⟩))
  have forward : G.edge 1 false 2 true = true := by
    obtain ⟨w, a, b, edge⟩ := last_edge (by decide) secondConnected
    rcases fin_three w with same | same | same
    · exact False.elim (Bool.false_ne_true ((noOuter a b).symm.trans (same ▸ edge)))
    · subst w
      cases a
      · cases b
        · exact False.elim (Bool.false_ne_true ((noUndirected 1 2).symm.trans edge))
        · exact edge
      · exact False.elim (Bool.false_ne_true ((noHeadAtMiddle b).symm.trans edge))
    · exact False.elim (Bool.false_ne_true ((G.loop_free 2 a b).symm.trans (same ▸ edge)))
  obtain ⟨a, edge⟩ := firstPair
  have optional : G.edge 0 false 1 true = true ∨ G.edge 0 true 1 true = true := by
    cases a
    · exact Or.inl edge
    · exact Or.inr edge
  exact ⟨optional, noReverseFirst, noOuter, forward, noHeadAtMiddle⟩

private theorem LCDGraph.third_has_no_outgoing {G : MixedGraph 3} (fig : LCDGraph G)
    (v : Fin 3) : G.edge 2 false v true = false := by
  rcases fin_three v with equal | equal | equal
  · subst v
    rw [G.symmetric, fig.noOuter]
  · subst v
    rw [G.symmetric, fig.noHeadAtMiddle]
  · subst v
    exact G.loop_free 2 false true

/-- In a Figure 12 graph X₃ cannot be a directed ancestor of any other vertex. -/
theorem LCDGraph.ancestor_from_third {G : MixedGraph 3} (fig : LCDGraph G)
    {v : Fin 3} (ancestor : G.directedAncestor 2 v) : v = 2 := by
  cases ancestor with
  | conditioned same => exact (eq_of_beq same).symm
  | parent edge _ => rw [fig.third_has_no_outgoing] at edge; contradiction

/-- Graphical conclusions (i)–(iii) of Proposition 16. -/
theorem LCDGraph.lcd_conclusions {G : MixedGraph 3} (fig : LCDGraph G) :
    (¬ G.directedAncestor 2 1) ∧ G.edge 1 false 2 true = true ∧ G.edge 1 true 2 true = false := by
  exact ⟨fun ancestor => (by decide : (1 : Fin 3) ≠ 2) (fig.ancestor_from_third ancestor),
    fig.forward, fig.noHeadAtMiddle true⟩

/-- Finite SCM representation for Eq. (6). The independent noise blocks
are multiplied in the observational law. The first block can contain noise
shared by X₁ and X₂. The response uses only X₂ and its own noise. -/
structure LCDFiniteSCM (U V X Y : Type) where
  upstreamStates : List U
  outcomeStates : List V
  upstreamMass : U → Rat
  outcomeMass : V → Rat
  treatment : U → X
  response : X → V → Y

namespace LCDFiniteSCM

variable {U V X Y : Type} [DecidableEq X] [DecidableEq Y]

def treatmentMass (M : LCDFiniteSCM U V X Y) (x : X) : Rat :=
  sumOver M.upstreamStates fun u => if M.treatment u = x then M.upstreamMass u else 0

def interventionMass (M : LCDFiniteSCM U V X Y) (x : X) (y : Y) : Rat :=
  sumOver M.outcomeStates fun v => if M.response x v = y then M.outcomeMass v else 0

def observationalMass (M : LCDFiniteSCM U V X Y) (x : X) (y : Y) : Rat :=
  sumOver M.upstreamStates fun u => sumOver M.outcomeStates fun v =>
    if M.treatment u = x ∧ M.response (M.treatment u) v = y
    then M.upstreamMass u * M.outcomeMass v else 0

/-- Equation (6) at supported treatment values in the factorized finite SCM. -/
theorem intervention_eq_observational_conditional (M : LCDFiniteSCM U V X Y) (x : X) (y : Y)
    (support : M.treatmentMass x ≠ 0) :
    M.interventionMass x y = M.observationalMass x y / M.treatmentMass x := by
  have joint : M.observationalMass x y = M.treatmentMass x * M.interventionMass x y := by
    unfold observationalMass treatmentMass interventionMass
    rw [← sum_product]
    apply sum_congr
    intro u _
    apply sum_congr
    intro v _
    by_cases treatment : M.treatment u = x
    · rw [treatment]
      by_cases response : M.response x v = y <;> simp [response, Rat.mul_zero]
    · simp [treatment, Rat.zero_mul]
  rw [joint, Rat.mul_comm, Rat.mul_div_cancel support]

end LCDFiniteSCM

end

end OpenCausalScience.Papers.MooijEtAl2020.JointCausalInference
