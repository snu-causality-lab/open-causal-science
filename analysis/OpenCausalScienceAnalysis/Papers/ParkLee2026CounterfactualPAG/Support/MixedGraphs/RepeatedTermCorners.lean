import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FreshTermDAG
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-!
# Four response-table corners for repeated-variable failure

CTF-IDC Appendix G, "Two copies of one variable", before adding positivity
resets. Each response-table cell depends on at most one of the two bits,
whereas the query jointly tests both bits.
-/

namespace CtfLean.RepeatedTermCorners

open WorldTerms FiniteExogenous FreshTermDAG

universe u n v

variable {Var : Type u} {Name : Var → Type v} {graph : Graph Var} {Node : Var → Type n}
variable (dag : NormalizedDAG Name graph Node) {varying : Var} (first second : Node varying)

private def enabled (a b : Bool) : RowEnabled (Node := Node) :=
  fun x node =>
    ((⟨x, node⟩ : Sigma Node) = ⟨varying, first⟩ → a = false) ∧
    ((⟨x, node⟩ : Sigma Node) = ⟨varying, second⟩ → b = false)

noncomputable def cornerModel (a b : Bool) : Model (Alphabet dag) Unit graph :=
  model dag (enabled first second a b)

noncomputable def corners (a b : Bool) : ResponseState (Alphabet dag) graph :=
  responseState (cornerModel dag first second a b) ()

private theorem cell_congr (left right : RowEnabled (Node := Node)) (x : Var)
    (inputs : ParentValues (Alphabet dag) graph x)
    (agree : ∀ node, row dag x node = inputs → (left x node ↔ right x node)) :
    (model dag left).mechanism x () inputs = (model dag right).mechanism x () inputs := by
  classical
  by_cases found : ∃ node, row dag x node = inputs
  · obtain ⟨node, actual⟩ := found
    by_cases accepts : left x node
    · rw [← actual, model_on_row dag left x node accepts,
        model_on_row dag right x node ((agree node actual).mp accepts)]
    · have leftReject (other : Node x) (same : row dag x other = inputs) : ¬ left x other :=
        (row_injective dag x (same.trans actual.symm)).symm ▸ accepts
      rw [model_off_row dag left x inputs leftReject,
        model_off_row dag right x inputs (fun other same accepted =>
          leftReject other same ((agree other same).mpr accepted))]
  · have noRow (node : Node x) (same : row dag x node = inputs) : False := found ⟨node, same⟩
    rw [model_off_row dag left x inputs (fun node same _ => noRow node same),
      model_off_row dag right x inputs (fun node same _ => noRow node same)]

theorem tables_elsewhere (a b : Bool) (x : Var) (other : x ≠ varying) :
    corners dag first second a b x = corners dag first second false false x := by
  funext inputs
  apply cell_congr
  intro node _
  have notFirst : (⟨x, node⟩ : Sigma Node) ≠ ⟨varying, first⟩ :=
    fun same => other (congrArg Sigma.fst same)
  have notSecond : (⟨x, node⟩ : Sigma Node) ≠ ⟨varying, second⟩ :=
    fun same => other (congrArg Sigma.fst same)
  simp [enabled, notFirst, notSecond]

theorem cell_single_bit (different : first ≠ second)
    (inputs : ParentValues (Alphabet dag) graph varying) :
    (∀ a b, corners dag first second a b varying inputs =
      corners dag first second false b varying inputs) ∨
    (∀ a b, corners dag first second a b varying inputs =
      corners dag first second a false varying inputs) := by
  classical
  by_cases selectedFirst : row dag varying first = inputs
  · right
    intro a b
    apply cell_congr
    intro node selected
    have same : node = first := row_injective dag varying (selected.trans selectedFirst.symm)
    subst node
    have notSecond : (⟨varying, first⟩ : Sigma Node) ≠ ⟨varying, second⟩ := by
      simpa using different
    simp [enabled, notSecond]
  · left
    intro a b
    apply cell_congr
    intro node selected
    have notFirst : (⟨varying, node⟩ : Sigma Node) ≠ ⟨varying, first⟩ := by
      intro same
      have sameNode : node = first := by simpa using same
      exact selectedFirst (sameNode ▸ selected)
    simp [enabled, notFirst]

theorem query_corner_iff (reaches : ReachesQuery dag) (a b : Bool) :
    Queried dag (cornerModel dag first second a b) () ↔ a = false ∧ b = false := by
  rw [cornerModel, queried_iff_all_enabled dag _ reaches]
  constructor
  · intro all
    exact ⟨(all varying first).1 rfl, (all varying second).2 rfl⟩
  · rintro ⟨rfl, rfl⟩ x node
    exact ⟨fun _ => rfl, fun _ => rfl⟩

#print axioms tables_elsewhere
#print axioms cell_single_bit
#print axioms query_corner_iff

end CtfLean.RepeatedTermCorners
