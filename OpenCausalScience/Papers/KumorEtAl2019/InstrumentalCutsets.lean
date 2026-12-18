module
public import Std

/-! Kumor, Chen and Bareinboim (NeurIPS 2019), Theorem 5.1 and Figure 2(b).
The graph replay uses Appendix A.1's ordinary trek-flow graph (no known
coefficients). The algebraic ratio takes the zero residual minor and
nonzero first-stage minor as hypotheses. -/

namespace OpenCausalScience.Papers.KumorEtAl2019.InstrumentalCutsets

@[expose] public section

abbrev Column (n : Nat) := Fin n → Rat

/-- A determinant with all columns other than the final column fixed. -/
structure Minor (n : Nat) where
  evaluate : Column n → Rat
  add : ∀ a b, evaluate (fun i => a i + b i) = evaluate a + evaluate b
  scale : ∀ (coefficient : Rat) a, evaluate (fun i => coefficient * a i) = coefficient * evaluate a

theorem coefficient_from_cutset_moments {n : Nat} (det : Minor n)
    (x y residual : Column n) (coefficient : Rat)
    (equation : y = fun i => coefficient * x i + residual i)
    (residualZero : det.evaluate residual = 0)
    (relevant : det.evaluate x ≠ 0) :
    det.evaluate y / det.evaluate x = coefficient := by
  rw [equation, det.add, det.scale, residualZero, Rat.add_zero,
    Rat.mul_div_cancel relevant]

def twoRowMinor (fixed : Column 2) : Minor 2 where
  evaluate last := fixed 0 * last 1 - fixed 1 * last 0
  add a b := by
    simp only
    grind
  scale coefficient a := by
    simp only
    grind

/-- In the displayed numeric realization of the Figure 2(b) graph, the
columns are covariances with z1, z2. Holding Cov(S,x2) fixed, the
residual y − 2·x1 has a zero minor even though its individual entries
are nonzero. -/
theorem figure2b_moment_ratio :
    let fixed : Column 2 := fun _ => 1
    let covX₁ : Column 2 := fun i => if i == 0 then 1 else 0
    let covY : Column 2 := fun i => if i == 0 then 10 else 8
    (twoRowMinor fixed).evaluate covY / (twoRowMinor fixed).evaluate covX₁ = 2 := by
  decide +kernel

/-- Figure 2(b) vertices z1, z2, w, x1, x2, x3, y in topological order. -/
def figure2bDirected (u v : Fin 7) : Bool :=
  ([(0, 2), (1, 2), (0, 3), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)] :
    List (Fin 7 × Fin 7)).contains (u, v)

def figure2bBidirected (u v : Fin 7) : Bool :=
  (u == 6 && 2 ≤ v.val && v.val < 6) || (v == 6 && 2 ≤ u.val && u.val < 6)

/-- An ordinary trek-flow node has a side (left or right) and a labeled vertex. -/
abbrev FlowNode := Bool × Fin 7

def figure2bFlow (dropTargetArrow : Bool) (a b : FlowNode) : Bool :=
  match a.1, b.1 with
  | false, false => figure2bDirected b.2 a.2
  | false, true => (a.2 == b.2) || figure2bBidirected a.2 b.2
  | true, false => false
  | true, true => figure2bDirected a.2 b.2 &&
      !(dropTargetArrow && a.2 == 3 && b.2 == 6)

def flowNodes : List FlowNode :=
  [false, true].flatMap fun side => (List.finRange 7).map fun v => (side, v)

def flowPaths (edge : FlowNode → FlowNode → Bool) (destination : FlowNode) :
    Nat → List FlowNode → FlowNode → List (List FlowNode)
  | 0, _, _ => []
  | fuel + 1, unvisited, current =>
    if current == destination then [[current]]
    else (unvisited.filter (edge current)).flatMap fun next =>
      (flowPaths edge destination fuel (unvisited.erase next) next).map (current :: ·)

def paths (edge : FlowNode → FlowNode → Bool) (source destination : FlowNode) :
    List (List FlowNode) :=
  flowPaths edge destination flowNodes.length (flowNodes.erase source) source

def twoDisjoint (edge : FlowNode → FlowNode → Bool) (s₁ s₂ t₁ t₂ : FlowNode) : Bool :=
  let paired (a b : FlowNode) := (paths edge s₁ a).any fun p =>
    (paths edge s₂ b).any fun q => p.all fun v => !q.contains v
  paired t₁ t₂ || paired t₂ t₁

/-- Figure 2(b): full flow to {x2,x1}, and full flow to {x2,y} before
the cut. No full flow to {x2,y} survives cutting the right x1 → y arrow. -/
theorem figure2b_cutset_replay :
    twoDisjoint (figure2bFlow false) (false, 0) (false, 1) (true, 4) (true, 3) = true ∧
    twoDisjoint (figure2bFlow false) (false, 0) (false, 1) (true, 4) (true, 6) = true ∧
    twoDisjoint (figure2bFlow true) (false, 0) (false, 1) (true, 4) (true, 6) = false := by
  decide

/-- In Figure 2(b), the outcome and its siblings are not in the source
set and each source has no incoming arrows. This excludes their ancestry
of the sources for Theorem 5.1's third condition. -/
theorem figure2b_source_boundary :
    (∀ parent child : Fin 7, child.val < 2 → figure2bDirected parent child = false) ∧
    (∀ source : Fin 7, source.val < 2 → figure2bBidirected 6 source = false) := by decide

end

end OpenCausalScience.Papers.KumorEtAl2019.InstrumentalCutsets
