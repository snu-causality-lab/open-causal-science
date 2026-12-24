import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGResponseRepresentation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CoveredTwoBows

/-! The actual edge-maximal completions over either side of a screened
reversal contain the common intermediate and their corresponding MAG. -/

namespace CtfLean.PAGCoverMembers

open BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension
open FiniteExogenous FiniteProjectionCover LEGResponseRepresentation LEGMarkSelection
open CoveredMarkLegitimacy CoveredReversalBow CoveredReversalPair CoveredTwoBows

variable {V : Type}

/-- Form the symmetric bidirected relation without changing endpoint marks. -/
def symmetricDiagram (g : Diagram V) : Diagram V :=
  ⟨g.directed, Spouses g⟩

theorem includes_symmetricDiagram (g : Diagram V) : Includes g (symmetricDiagram g) :=
  ⟨fun {_ _} edge => edge, fun {_ _} edge => Or.inl edge⟩

private theorem marked_symmetric_iff (g : Diagram V) (x y : V) (a b : Bool) :
    markedEdge (symmetricDiagram g) x a y b ↔ markedEdge g x a y b := by
  unfold markedEdge symmetricDiagram Spouses
  have both : ((g.bidirected x y ∨ g.bidirected y x) ∨
      (g.bidirected y x ∨ g.bidirected x y)) ↔ (g.bidirected x y ∨ g.bidirected y x) :=
    ⟨fun h => h.elim id Or.symm, Or.inl⟩
  exact or_congr Iff.rfl (or_congr Iff.rfl (and_congr_right fun _ => and_congr_right fun _ => both))

private theorem path_from_symmetric {g : Diagram V} {ok : V → Prop} {x y : V}
    {a b : Bool} {internal : List V}
    (path : ColliderPath (symmetricDiagram g) ok x a y b internal) :
    ColliderPath g ok x a y b internal := by
  induction path with
  | single distinct edge =>
    exact .single distinct ((marked_symmetric_iff g _ _ _ _).mp edge)
  | prepend first last absent edge okHere _ ih =>
    exact .prepend first last absent ((marked_symmetric_iff g _ _ _ _).mp edge) okHere ih

theorem symmetricDiagram_projects {g mag : Diagram V} (projects : ProjectsTo g mag) :
    ProjectsTo (symmetricDiagram g) mag := by
  have adjacency (s t : V) : projectedAdj (symmetricDiagram g) s t ↔ projectedAdj g s t := by
    constructor
    · rintro ⟨a, b, internal, path⟩
      exact ⟨a, b, internal, path_from_symmetric path⟩
    · rintro ⟨a, b, internal, path⟩
      exact ⟨a, b, internal, path.mono (g := g) (h := symmetricDiagram g) (fun _ _ edge => edge) (fun _ _ edge => Or.inl edge)⟩
  exact ⟨fun s t => (adjacency s t).trans (projects.adjacency s t),
    fun s t => (and_congr (adjacency s t) Iff.rfl).trans (projects.directed s t),
    fun s t => (and_congr (adjacency s t) Iff.rfl).trans (projects.bidirected s t)⟩

theorem symmetricDiagram_compatible {g mag : Diagram V} (acyclic : Acyclic g)
    (loopless : ∀ x, ¬ Spouses g x x) (projects : ProjectsTo g mag) :
    CompatibleWith mag (symmetricDiagram g) :=
  ⟨acyclic, fun _ _ edge => edge.elim Or.inr Or.inl, loopless, symmetricDiagram_projects projects⟩

theorem compatible_contains_completion {g mag : Diagram V}
    (maximal : MaximalCompatible (CompatibleWith mag) g) :
    Includes (completion g) g := by
  let valid := maximal.1
  have projected := completion_preserves_projection g valid.acyclic
  have compatible : CompatibleWith mag (completion g) :=
    ⟨completion_acyclic g valid.acyclic,
      fun s t edge => edge.elim (fun original => Or.inl (valid.symmetric s t original))
        (fun added => Or.inr ((valid.projects.bidirected t s).mpr
          (((valid.projects.bidirected s t).mp added).elim Or.inr Or.inl))),
      fun s edge => edge.elim (valid.irreflexive s) (fun added => added.2.1 (.refl s)),
      ⟨fun s t => (completion_projectedAdj_iff g valid.acyclic s t).trans (valid.projects.adjacency s t),
        fun s t => (projected.1 s t).trans (valid.projects.directed s t),
        fun s t => (projected.2 s t).trans (valid.projects.bidirected s t)⟩⟩
  exact maximal.2 (completion g) compatible ⟨fun {_ _} edge => .inl edge, fun {_ _} edge => .inl edge⟩

theorem maximal_contains_MAG {g mag : Diagram V}
    (maximal : MaximalCompatible (CompatibleWith mag) g) :
    Includes mag g := by
  have complete := compatible_contains_completion maximal
  exact ⟨fun {s t} direct => complete.1 (.inr ((maximal.1.projects.directed s t).mpr direct)),
    fun {s t} pair => complete.2 (.inr ((maximal.1.projects.bidirected s t).mpr (.inl pair)))⟩

theorem maximal_directed_matches_MAG {g mag : Diagram V}
    (maximal : MaximalCompatible (CompatibleWith mag) g) (s t : V) :
    g.directed s t ↔ mag.directed s t := by
  refine ⟨?_, fun edge => (maximal_contains_MAG maximal).1 edge⟩
  intro edge
  have different : s ≠ t := by
    intro equal
    subst t
    exact maximal.1.acyclic edge (.refl s)
  exact (maximal.1.projects.directed s t).mp
    ⟨⟨false, true, [], .single different (.inl ⟨rfl, rfl, edge⟩)⟩, .tail (.refl s) edge⟩

theorem compatible_spouses_loopless {g mag : Diagram V} (valid : CompatibleWith mag g) :
    ∀ x, ¬ Spouses g x x := fun x edge => edge.elim (valid.irreflexive x) (valid.irreflexive x)

/-- Pick actual maximal members of both fixed MAG classes above the common
intermediate. Both inclusions admit response-preserving inactive padding. -/
theorem covered_edge_has_maximal_completions {g : Diagram V} {a b : V}
    (finite : Enumerated V) (mag : BaseMAG g) (covered : CoveredDirectedEdge g a b)
    (reverseMAG : BaseMAG (reverseCoveredArrow g a b)) :
    let intermediate := markChanged g a b
    ∃ first second : Diagram V,
      MaximalCompatible (CompatibleWith g) first ∧ Includes intermediate first ∧
      MaximalCompatible (CompatibleWith (reverseCoveredArrow g a b)) second ∧ Includes intermediate second := by
  let intermediate := markChanged g a b
  have base := (covered_reversal_shares_intermediate_MAG mag covered reverseMAG).1
  have loopless (x : V) : ¬ Spouses intermediate x x :=
    fun edge => (base.ancestral x x edge).1 (.refl x)
  obtain ⟨firstAcyclic, firstProjects, _⟩ := covered_bow_projects_back mag covered
  obtain ⟨secondAcyclic, secondProjects, _⟩ := common_intermediate_bow_projects_to_reverse mag covered reverseMAG
  obtain ⟨first, firstIncluded, firstMaximal⟩ := compatible_maximal_extension finite (CompatibleWith g)
    (symmetricDiagram (addDirected intermediate a b))
    (symmetricDiagram_compatible firstAcyclic loopless firstProjects)
  obtain ⟨second, secondIncluded, secondMaximal⟩ := compatible_maximal_extension finite
    (CompatibleWith (reverseCoveredArrow g a b)) (symmetricDiagram (addDirected intermediate b a))
    (symmetricDiagram_compatible secondAcyclic loopless secondProjects)
  exact ⟨first, second, firstMaximal,
    ⟨fun {_ _} edge => firstIncluded.1 (.inl edge), fun {_ _} edge => firstIncluded.2 (.inl edge)⟩,
    secondMaximal, ⟨fun {_ _} edge => secondIncluded.1 (.inl edge), fun {_ _} edge => secondIncluded.2 (.inl edge)⟩⟩

#print axioms maximal_contains_MAG
#print axioms maximal_directed_matches_MAG
#print axioms covered_edge_has_maximal_completions

end CtfLean.PAGCoverMembers
