module
public import OpenCausalScience.Graph.SigmaSeparation

/-! # The adjustment graph in Figure 1

Forré and Mooij, UAI proceedings (2020), Theorem 8.2 and Figure 1.
https://proceedings.mlr.press/v115/forre20a/forre20a.pdf#page=7
-/

namespace OpenCausalScience.Papers.ForreMooij2020.Figure1

open MixedGraph

@[expose] public section

abbrev Node := Fin 11

def c : Node := 0
def z₀ : Node := 1
def l₁ : Node := 2
def w : Node := 3
def iX : Node := 4
def x : Node := 5
def y : Node := 6
def z₁ : Node := 7
def z₂ : Node := 8
def l₂ : Node := 9
def s : Node := 10

def arrows : List (Node × Node) :=
  [(c, z₀), (z₀, l₁), (l₁, w), (w, z₀), (z₀, x), (iX, x), (x, y),
    (x, z₁), (z₁, s), (z₁, z₂), (l₂, z₂), (l₂, y)]

def bidirected : List (Node × Node) := [(l₁, y)]

def fromEdges (directed spouses : List (Node × Node)) : MixedGraph 11 where
  edge u a v b := if u = v then false else
    match a, b with
    | false, false => false
    | false, true => directed.contains (u, v)
    | true, false => directed.contains (v, u)
    | true, true => spouses.contains (u, v) || spouses.contains (v, u)
  symmetric := by
    intro u a v b
    by_cases eq : u = v
    · simp [eq]
    · have ne : v ≠ u := Ne.symm eq
      cases a <;> cases b <;> simp [eq, ne, Bool.or_comm]
  loop_free := by simp
  no_arrow_of_undirected := by
    intro u v _ _ h
    by_cases eq : u = v <;> simp [eq] at h

def graph : MixedGraph 11 := fromEdges arrows bidirected

/-- The only edge removed by fixing W in Figure 1 is the arrow L₁ → W. -/
def graphDoW : MixedGraph 11 :=
  fromEdges (arrows.filter fun (_, target) => target != w) bidirected

def mask (nodes : List Node) : Node → Bool := nodes.contains

/-- The four graphical premises of Theorem 8.2 in the order given in the paper. -/
def AdjustmentConditions (G : MixedGraph 11) : Prop :=
  (¬ G.SigmaWalkConnected (mask [z₀, l₁, l₂]) (mask [iX]) (mask [c])) ∧
  (¬ G.SigmaWalkConnected (mask [y]) (mask [iX, z₁, z₂]) (mask [c, x, z₀, l₁, l₂])) ∧
  (¬ G.SigmaWalkConnected (mask [y]) (mask [s]) (mask [c, x, z₀, z₁, z₂])) ∧
  (¬ G.SigmaWalkConnected (mask [l₁, l₂]) (mask [x]) (mask [c, z₀, z₁, z₂]))

section
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem figure1_adjustment_conditions : AdjustmentConditions graph := by
  unfold AdjustmentConditions
  repeat' apply And.intro
  all_goals apply (sigma_separated_iff_no_walk _ _ _ _).mp; cbv

theorem figure1_adjustment_conditions_after_fixing_w : AdjustmentConditions graphDoW := by
  unfold AdjustmentConditions
  repeat' apply And.intro
  all_goals apply (sigma_separated_iff_no_walk _ _ _ _).mp; cbv

/-- Conditioning on Z₂ opens the collider in Y ← L₂ → Z₂ ← Z₁ → S.
Omitting Z₁ from the third criterion exposes this selection path. -/
theorem selection_path_without_z₁ :
    graph.SigmaWalkConnected (mask [y]) (mask [s]) (mask [c, x, z₀, z₂]) := by
  let cond := mask [c, x, z₀, z₂]
  have turn₁ : graph.SigmaStep cond (y, l₂, false) (l₂, z₂, true) :=
    ⟨rfl, false, rfl, .inl rfl⟩
  have turn₂ : graph.SigmaStep cond (l₂, z₂, true) (z₂, z₁, false) :=
    ⟨rfl, true, rfl, .conditioned rfl⟩
  have turn₃ : graph.SigmaStep cond (z₂, z₁, false) (z₁, s, true) :=
    ⟨rfl, false, rfl, .inl rfl⟩
  exact .inr ⟨(y, l₂, false), (z₁, s, true), ⟨rfl, true, rfl⟩,
    .extend (.extend (.extend (.refl _) turn₁) turn₂) turn₃, rfl, rfl, rfl⟩

/-- The three vertices with feedback before W is fixed lie in distinct
strongly connected components in the intervened graph. -/
theorem feedback_component_broken :
    graph.sameSCC z₀ l₁ ∧ graph.sameSCC z₀ w ∧
    ¬ graphDoW.sameSCC z₀ l₁ ∧ ¬ graphDoW.sameSCC z₀ w ∧ ¬ graphDoW.sameSCC l₁ w := by
  refine ⟨(sameSCCBool_iff _ _ _).mp ?_, (sameSCCBool_iff _ _ _).mp ?_,
    fun h => ?_, fun h => ?_, fun h => ?_⟩
  · cbv
  · cbv
  · have closed : sameSCCBool graphDoW.directedAncestors z₀ l₁ = false := by cbv
    exact Bool.false_ne_true (closed.symm.trans ((sameSCCBool_iff _ _ _).mpr h))
  · have closed : sameSCCBool graphDoW.directedAncestors z₀ w = false := by cbv
    exact Bool.false_ne_true (closed.symm.trans ((sameSCCBool_iff _ _ _).mpr h))
  · have closed : sameSCCBool graphDoW.directedAncestors l₁ w = false := by cbv
    exact Bool.false_ne_true (closed.symm.trans ((sameSCCBool_iff _ _ _).mpr h))

end

end

end OpenCausalScience.Papers.ForreMooij2020.Figure1
