module
public import OpenCausalScience.Papers.ShpitserEtAl2018.MaximalAridProjection
public import OpenCausalScience.Graph.DirectedMixedGraph

/-! # Figures 2 and 4: maximal arid projections

Shpitser, Evans and Richardson, UAI 2018, Figure 2 (p. 5) and Figure 4 (p. 9).
The projections of Definition 13 are evaluated by the kernel and compared
edge by edge with the published panels. Proposition 21 then shows that the
published panels (b) and (d) of Figure 2 and (b) of Figure 4 are arid and
maximal. Figure 4(b) is not ancestral, as noted in §7.

Source: https://www.auai.org/uai2018/proceedings/papers/255.pdf#page=5
-/

namespace OpenCausalScience.Papers.ShpitserEtAl2018.Figures

open TianPearl2003.IdentifyRecurrence TianPearl2003.IdentifyReachability
open Shpitser2023.FixedPointObstruction RichardsonEtAl2023.ReachableClosure
open MaximalAridProjection

@[expose] public section

/-! ## Figure 2 -/

/-- Figure 2(a), with `a, b, c` as 0, 1, 2: `a → b → c` and `b ↔ c`. -/
def figure2a : MixedGraph 3 := MixedGraph.ofArcs [(0, 1), (1, 2)] [(1, 2)]

/-- Figure 2(b): `a → b → c` and `a → c`. -/
def figure2b : MixedGraph 3 := MixedGraph.ofArcs [(0, 1), (1, 2), (0, 2)] []

/-- Figure 2(c): `b → a`, `b → c`, `a ↔ b` and `b ↔ c`. -/
def figure2c : MixedGraph 3 := MixedGraph.ofArcs [(1, 0), (1, 2)] [(0, 1), (1, 2)]

/-- Figure 2(d): `b → a`, `b → c` and `a ↔ c`. -/
def figure2d : MixedGraph 3 := MixedGraph.ofArcs [(1, 0), (1, 2)] [(0, 2)]

theorem figure2a_ranked : ∀ u v, figure2a.edge u false v true = true → u.val < v.val := by
  decide +kernel

/-- In (c) the source `b` has rank 0 and the other vertices rank 1. -/
def figure2cRank (v : Fin 3) : Nat := if v = 1 then 0 else 1

theorem figure2c_ranked :
    ∀ u v, figure2c.edge u false v true = true → figure2cRank u < figure2cRank v := by
  decide +kernel

/-- In (a), `⟨c⟩ = {b, c}`; in (c), `⟨a⟩ = {a, b}` and `⟨c⟩ = {b, c}`. -/
theorem figure2_closures :
    reachableClosure figure2a (List.finRange 3) [2] = [1, 2] ∧
      reachableClosure figure2c (List.finRange 3) [0] = [0, 1] ∧
      reachableClosure figure2c (List.finRange 3) [2] = [1, 2] := by
  decide +kernel

theorem figure2_arid :
    ¬ Arid figure2a ∧ Arid figure2b ∧ ¬ Arid figure2c ∧ Arid figure2d := by
  decide +kernel

/-- Figure 2: the maximal arid projection of (a) is (b). -/
theorem figure2a_projection : maximalAridProjection figure2a (List.finRange 3) = figure2b := by
  apply mixedGraph_ext
  funext u a v b
  revert u a v b
  decide +kernel

/-- Figure 2: the maximal arid projection of (c) is (d). -/
theorem figure2c_projection : maximalAridProjection figure2c (List.finRange 3) = figure2d := by
  apply mixedGraph_ext
  funext u a v b
  revert u a v b
  decide +kernel

/-- Proposition 21 applied to Figure 2: panels (b) and (d) are arid and maximal. -/
theorem figure2_maximal_arid :
    Arid figure2b ∧ Maximal figure2b (List.finRange 3) ∧
      Arid figure2d ∧ Maximal figure2d (List.finRange 3) := by
  rw [← figure2a_projection, ← figure2c_projection]
  exact ⟨projection_arid (fun v => v.val) figure2a_ranked,
    projection_maximal (fun v => v.val) figure2a_ranked,
    projection_arid figure2cRank figure2c_ranked, projection_maximal figure2cRank figure2c_ranked⟩

/-! ## Figure 4 -/

/-- Figure 4(a), with `t, x, bp, Δbmi, y` as 0–4: `t → x → bp → Δbmi → y`,
`x → Δbmi`, `x → y`, `x ↔ bp` and `bp ↔ y`. -/
def figure4a : MixedGraph 5 :=
  MixedGraph.ofArcs [(0, 1), (1, 2), (2, 3), (3, 4), (1, 3), (1, 4)] [(1, 2), (2, 4)]

/-- Figure 4(b): the arrows of (a) together with `t → bp`, and only `bp ↔ y`. -/
def figure4b : MixedGraph 5 :=
  MixedGraph.ofArcs [(0, 1), (0, 2), (1, 2), (2, 3), (3, 4), (1, 3), (1, 4)] [(2, 4)]

theorem figure4a_ranked : ∀ u v, figure4a.edge u false v true = true → u.val < v.val := by
  decide +kernel

/-- In (a), `⟨bp⟩ = {x, bp}` and `⟨{bp, y}⟩ = {x, bp, y}`. -/
theorem figure4a_closures :
    reachableClosure figure4a (List.finRange 5) [2] = [1, 2] ∧
      reachableClosure figure4a (List.finRange 5) [2, 4] = [1, 2, 4] := by
  decide +kernel

/-- Figure 4: the maximal arid projection of (a) is (b). -/
theorem figure4a_projection : maximalAridProjection figure4a (List.finRange 5) = figure4b := by
  apply mixedGraph_ext
  funext u a v b
  revert u a v b
  decide +kernel

/-- Section 7: (a) is not arid, (b) is arid and maximal but not ancestral, since
`bp ↔ y` and `bp → Δbmi → y`. -/
theorem figure4_properties :
    ¬ Arid figure4a ∧ Arid figure4b ∧ Maximal figure4b (List.finRange 5) ∧
      ¬ Ancestral figure4b := by
  refine ⟨by decide +kernel, ?_, ?_, fun ancestral => ancestral 4 2 (by decide) ?_⟩
  · rw [← figure4a_projection]
    exact projection_arid (fun v => v.val) figure4a_ranked
  · rw [← figure4a_projection]
    exact projection_maximal (fun v => v.val) figure4a_ranked
  · exact (mem_descendants_iff _ _ 2 4).mp (by decide +kernel)

end
end OpenCausalScience.Papers.ShpitserEtAl2018.Figures
