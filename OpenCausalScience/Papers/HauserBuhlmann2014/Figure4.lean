module
public import OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2

/-! Hauser and Bühlmann (arXiv:1205.4174v3), Figure 4 on p. 8 and the remark on p. 9. The source
labels 1–5 are the `Fin 5` indices 0–4. The observational essential graph has the line `1 — 2`
and the six lines among `{2, 3, 4, 5}`, so `ω = 4` and Corollary 2 gives two targets.
https://arxiv.org/abs/1205.4174v3 -/

namespace OpenCausalScience.Papers.HauserBuhlmann2014.Figure4

open OpenCausalScience.Discovery.SeparatingSystem
open OpenCausalScience.Papers.HauserBuhlmann2012.InterventionalEquivalence
open OpenCausalScience.Papers.HauserBuhlmann2012.EssentialGraph
open OpenCausalScience.Papers.HauserBuhlmann2014.Corollary2
open OpenCausalScience.Papers.VermaPearl1990.DAGEquivalence

@[expose] public section

abbrev v1 : Fin 5 := 0
abbrev v2 : Fin 5 := 1
abbrev v3 : Fin 5 := 2
abbrev v4 : Fin 5 := 3
abbrev v5 : Fin 5 := 4

def edgesD : List (Fin 5 × Fin 5) :=
  [(v2, v1), (v2, v3), (v2, v4), (v2, v5), (v3, v4), (v3, v5), (v5, v4)]

/-- The representative `D` of Figure 4(b). -/
def d : DAG 5 where
  edge u v := edgesD.contains (u, v)
  rank v := ([1, 0, 1, 3, 2] : List Nat)[v.val]!
  edge_increases := by decide

/-- Observational data, `I = {∅}`. -/
def observational : List (Target 5) := [fun _ => false]

theorem observational_conservative : Conservative observational :=
  fun _ => ⟨fun _ => false, List.mem_cons_self, rfl⟩

/-- The target consisting of the listed vertices. -/
def target (vertices : List (Fin 5)) : Target 5 := fun v => vertices.contains v

/-- The targets `{1, 2, 3}` and `{1, 3, 4}` proposed by OptUnb in Figure 4(c). -/
def optUnbTargets : Fin 2 → Target 5 :=
  fun j => if j.val = 0 then target [v1, v2, v3] else target [v1, v3, v4]

/-- The proper coloring of the first row of Figure 4(c), with colors `1, …, 4`. -/
def coloring (v : Fin 5) : Nat := ([1, 2, 1, 3, 4] : List Nat)[v.val]!

/-- The same coloring with colors `0, …, 3`. -/
def shiftedColoring (v : Fin 5) : Nat := coloring v - 1

private theorem coloring_checks :
    (∀ u v, d.edge u v = true ∨ d.edge v u = true →
      coloring u ≠ coloring v ∧ shiftedColoring u ≠ shiftedColoring v) ∧
      ∀ v, 1 ≤ coloring v ∧ coloring v ≤ 4 ∧ shiftedColoring v < 4 := by
  decide

/-- The OptUnb targets separate both endpoints of every skeleton edge. -/
private theorem optUnb_separates : ∀ u v, d.edge u v = true ∨ d.edge v u = true →
    UnorderedPairCondition optUnbTargets u v := by
  decide

/-- The two OptUnb targets identify every DAG of the class: the last row of Figure 4(c). -/
theorem optUnb_targets_identify : IdentifiesClass observational d optUnbTargets :=
  identifies_of_separates_lines observational_conservative fun u v line =>
    optUnb_separates u v (line_adjacent observational_conservative line)

theorem optUnb_identifies_d : Identified (observational ++ List.ofFn optUnbTargets) d :=
  optUnb_targets_identify d fun _ _ _ _ _ => Iff.rfl

/-- The binary targets of the printed coloring with `⌈log₂ 4⌉ = 2` positions are `{1, 3, 4}` and
`{2, 4}`. -/
theorem binary_targets_eq :
    ceilLog2 4 = 2 ∧ (∀ v, bitDesign coloring 2 ⟨0, by decide⟩ v = target [v1, v3, v4] v) ∧
      ∀ v, bitDesign coloring 2 ⟨1, by decide⟩ v = target [v2, v4] v := by
  decide

/-- The largest color `4` has the binary representation `100` of length three, not
`⌈log₂ 4⌉ = 2`. Vertex 5, colored `4`, lies in neither binary target, and the two targets still
identify the class (`binary_targets_identify`). -/
theorem largest_color_length :
    ceilLog2 4 = 2 ∧ (4 : Nat).testBit 2 = true ∧ 4 < 2 ^ 3 ∧
      bitDesign coloring 2 ⟨0, by decide⟩ v5 = false ∧
      bitDesign coloring 2 ⟨1, by decide⟩ v5 = false := by
  decide

theorem binary_targets_identify :
    IdentifiesClass observational d (bitDesign coloring (ceilLog2 4)) :=
  identifies_of_coloring_from_one observational_conservative
    (fun u v line => (coloring_checks.1 u v (line_adjacent observational_conservative line)).1)
    (fun v => ⟨(coloring_checks.2 v).1, (coloring_checks.2 v).2.1⟩)

/-- With colors `0, …, 3` the binary targets are `{2, 5}` and `{4, 5}`, the alternative targets
named on p. 9. -/
theorem shifted_targets_eq :
    (∀ v, bitDesign shiftedColoring 2 ⟨0, by decide⟩ v = target [v2, v5] v) ∧
      ∀ v, bitDesign shiftedColoring 2 ⟨1, by decide⟩ v = target [v4, v5] v := by
  decide

theorem shifted_targets_identify :
    IdentifiesClass observational d (bitDesign shiftedColoring 2) :=
  identifies_of_coloring observational_conservative
    (fun u v line => (coloring_checks.1 u v (line_adjacent observational_conservative line)).2)
    (fun v => (coloring_checks.2 v).2.2)

/-! ## The clique `{2, 3, 4, 5}` -/

def clique : Fin 4 → Fin 5 := fun a => ⟨a.val + 1, by omega⟩

/-- Ranks with `clique a` first, `clique b` second, the rest of the clique next and `1` last. -/
def witnessRank (a b : Fin 4) (v : Fin 5) : Nat :=
  if v = clique a then 0 else if v = clique b then 1 else if v = v1 then 10 else v.val + 2

/-- The skeleton of `D` oriented by `witnessRank a b`. -/
def witness (a b : Fin 4) : DAG 5 where
  edge u v := adjacentTest d u v && decide (witnessRank a b u < witnessRank a b v)
  rank := witnessRank a b
  edge_increases _ _ h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

private theorem witness_checks : ∀ a b : Fin 4, a ≠ b →
    cutSignaturesMatch observational d (witness a b) = true ∧
      (witness a b).edge (clique a) (clique b) = true ∧
      ∀ w, w ≠ clique a → w ≠ clique b →
        ((witness a b).edge w (clique a) = true ↔ (witness a b).edge w (clique b) = true) := by
  decide

theorem clique_coverable : ∀ a b, a ≠ b → ∃ G, Equivalent observational d G ∧
    G.edge (clique a) (clique b) = true ∧
    ∀ w, w ≠ clique a → w ≠ clique b →
      (G.edge w (clique a) = true ↔ G.edge w (clique b) = true) := by
  intro a b distinct
  obtain ⟨matched, forward, covered⟩ := witness_checks a b distinct
  exact ⟨witness a b, (cutSignaturesMatch_iff observational d (witness a b)).mp matched,
    forward, covered⟩

theorem clique_lines : ∀ a b, a ≠ b → Line observational d (clique a) (clique b) := by
  intro a b distinct
  obtain ⟨G₁, first, forward, _⟩ := clique_coverable a b distinct
  obtain ⟨G₂, second, backward, _⟩ := clique_coverable b a (Ne.symm distinct)
  exact ⟨⟨G₁, first, forward⟩, ⟨G₂, second, backward⟩⟩

/-- Corollary 2 for Figure 4: `k` added targets identify every DAG of the class exactly when
`2 ≤ k`. -/
theorem target_count (k : Nat) :
    (∃ J : Fin k → Target 5, IdentifiesClass observational d J) ↔ 2 ≤ k := by
  have count := identifies_iff_ceilLog2_le observational_conservative shiftedColoring
    (fun u v line => (coloring_checks.1 u v (line_adjacent observational_conservative line)).2)
    (fun v => (coloring_checks.2 v).2.2) clique clique_lines clique_coverable k
  have four : ceilLog2 4 = 2 := by decide
  rwa [four] at count

/-! ## The second row of Figure 4(c) -/

/-- The family `{∅, {1, 2, 3}}` after the first OptUnb target. -/
def firstStep : List (Target 5) := [fun _ => false, target [v1, v2, v3]]

theorem firstStep_conservative : Conservative firstStep :=
  fun _ => ⟨fun _ => false, List.mem_cons_self, rfl⟩

/-- The skeleton of `D` oriented by the listed ranks. -/
def oriented (ranks : List Nat) : DAG 5 where
  edge u v := adjacentTest d u v && decide (ranks[u.val]! < ranks[v.val]!)
  rank v := ranks[v.val]!
  edge_increases _ _ h := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

private theorem first_step_checks :
    cutSignaturesMatch firstStep d (oriented [0, 1, 2, 4, 3]) = true ∧
      cutSignaturesMatch firstStep d (oriented [2, 1, 0, 4, 3]) = true ∧
      cutSignaturesMatch firstStep d (oriented [2, 0, 1, 3, 4]) = true ∧
      (oriented [0, 1, 2, 4, 3]).edge v1 v2 = true ∧ d.edge v2 v1 = true ∧
      d.edge v2 v3 = true ∧ (oriented [2, 1, 0, 4, 3]).edge v3 v2 = true ∧
      (oriented [2, 0, 1, 3, 4]).edge v4 v5 = true ∧ d.edge v5 v4 = true := by
  decide

/-- After `{1, 2, 3}`, the lines `1 — 2`, `2 — 3` and `4 — 5` remain. -/
theorem first_step_lines :
    Line firstStep d v1 v2 ∧ Line firstStep d v2 v3 ∧ Line firstStep d v4 v5 := by
  obtain ⟨m₁, m₂, m₃, e₁, e₂, e₃, e₄, e₅, e₆⟩ := first_step_checks
  have refl : Equivalent firstStep d d := fun _ _ _ _ _ => Iff.rfl
  have in₁ := (cutSignaturesMatch_iff firstStep d _).mp m₁
  have in₂ := (cutSignaturesMatch_iff firstStep d _).mp m₂
  have in₃ := (cutSignaturesMatch_iff firstStep d _).mp m₃
  exact ⟨⟨⟨_, in₁, e₁⟩, ⟨d, refl, e₂⟩⟩, ⟨⟨d, refl, e₃⟩, ⟨_, in₂, e₄⟩⟩,
    ⟨⟨_, in₃, e₅⟩, ⟨d, refl, e₆⟩⟩⟩

private theorem first_step_pairs : ∀ u v, d.edge u v = true ∨ d.edge v u = true →
    (∀ t ∈ firstStep, t u = t v) →
    (u, v) ∈ [(v1, v2), (v2, v1), (v2, v3), (v3, v2), (v4, v5), (v5, v4)] := by
  decide

/-- No other pair is a line after `{1, 2, 3}`: the remaining edges are arrows. -/
theorem first_step_only_lines (u v : Fin 5) (line : Line firstStep d u v) :
    (u, v) ∈ [(v1, v2), (v2, v1), (v2, v3), (v3, v2), (v4, v5), (v5, v4)] :=
  first_step_pairs u v (line_adjacent firstStep_conservative line)
    (line_not_separated firstStep_conservative line)

end

end OpenCausalScience.Papers.HauserBuhlmann2014.Figure4
