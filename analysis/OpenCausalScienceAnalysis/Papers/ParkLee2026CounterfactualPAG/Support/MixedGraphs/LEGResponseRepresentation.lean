import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.InducedMAG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SCMMarkTransfer
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteProjectionCover

/-!
# Response-preserving cover for a supplied LEG move sequence

The input is a legitimately connected target MAG. On the same observed
variables and alphabets, the representative uses one vector root per
maximal bidirected clique of an inclusion-maximal compatible diagram.
Its pointwise response equality uses the original root realization and
the same regrouping in every world. The construction of a LEG sequence
from a PAG is a separate assumption.
-/

namespace CtfLean.LEGResponseRepresentation

open WorldTerms FiniteExogenous HiddenElimination ObservedProjection
  BowDownward LatentProjection MaximalProjectionCompletion MAGMarkExtension
  MSeparation ProjectionMConnection InducedMAG FiniteProjectionCover

universe v w r

variable {V Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type w}
variable {graph : Graph Full} {visible : Full → Prop}

structure CompatibleWith (target : Diagram V) (diagram : Diagram V) : Prop where
  acyclic : Acyclic diagram
  symmetric : ∀ x y, diagram.bidirected x y → diagram.bidirected y x
  irreflexive : ∀ x, ¬ diagram.bidirected x x
  projects : ProjectsTo diagram target

private theorem ordinary_symmetric (scm : RootSCM Value RootValue graph)
    (s t : Observed visible) (fork : (ordinaryProjection scm visible).bidirected s t) :
    (ordinaryProjection scm visible).bidirected t s := by
  obtain ⟨different, common, left, right, hidden, toLeft, toRight, disjoint⟩ := fork
  exact ⟨Ne.symm different, common, right, left, hidden, toRight, toLeft,
    fun node onRight onLeft => disjoint node onLeft onRight⟩

private theorem ordinary_irreflexive (scm : RootSCM Value RootValue graph) (s : Observed visible) :
    ¬ (ordinaryProjection scm visible).bidirected s s := fun fork => fork.1 rfl

private theorem strict_ancestral_rank {ranked : Graph V} {s t : V}
    (path : Ancestor ranked.parent s t) (distinct : s ≠ t) : ranked.rank s < ranked.rank t := by
  cases path with
  | refl => exact (distinct rfl).elim
  | tail earlier step =>
    exact Nat.lt_of_le_of_lt (ancestor_rank_le ranked.rank (fun direct => ranked.parentBefore direct) earlier)
      (ranked.parentBefore step)

/-- Diagrams above the transported ordinary projection, in the same fixed
MAG class, can use its rank because they have the same ancestral relation. -/
def rankedCompletion (transported : RootSCM Value RootValue graph)
    {leg completed : Diagram (Observed visible)}
    (source : ProjectsTo (ordinaryProjection transported visible) leg)
    (compatible : CompatibleWith leg completed) : Graph (Observed visible) where
  parent := completed.directed
  rank := (observedGraph graph visible).rank
  parentBefore := by
    intro x y step
    have different : x ≠ y := by
      intro equal
      subst y
      exact compatible.acyclic step (.refl x)
    have fromCompletion := Ancestor.tail (Ancestor.refl x) step
    have inMAG := (projection_ancestry_iff compatible.acyclic compatible.projects x y).mp fromCompletion
    have inSource := (projection_ancestry_iff (SCMMarkTransfer.ordinary_projection_acyclic transported visible)
      source x y).mpr inMAG
    exact strict_ancestral_rank inSource different

/-- For each maximal clique, the root is the product of exactly those
primitive coordinates assigned to that clique. -/
noncomputable def groupedCliqueSCM (transported : RootSCM Value RootValue graph)
    (targetGraph : Graph (Observed visible)) (bidir : Rel (Observed visible))
    (included : ∀ p x, ObservedParent graph visible p x → targetGraph.parent p x)
    (group : Root → MaximalClique bidir)
    (covered : ∀ root x, ProjectedRoot transported visible root x → (group root).val x) :
    RootSCM (ObservedValue Value visible) (GroupedSlots RootValue group) targetGraph where
  scope K x := K.val x
  mechanism x roots parents :=
    (groupedLocalModel transported visible group (fun K node => K.val node) covered
      targetGraph included).mechanism x roots parents

structure Representative (original : RootSCM Value RootValue graph) (visible : Full → Prop)
    (leg : Diagram (Observed visible)) where
  completed : Diagram (Observed visible)
  maximal : MaximalCompatible (CompatibleWith leg) completed
  ranked : Graph (Observed visible)
  exactDirected : ∀ x y, ranked.parent x y ↔ completed.directed x y
  group : Root → MaximalClique completed.bidirected
  scm : RootSCM (ObservedValue Value visible) (GroupedSlots RootValue group) ranked
  exactScope : ∀ clique x, scm.scope clique x ↔ clique.val x
  equalHard : ∀ state hard x,
    runHard scm.toModel (groupState group state) hard x =
      evalFullObservedHard original visible state hard x

/-- Transform along the supplied legitimate sequence, extend within the
fixed target MAG, choose maximal cliques, and preserve every hard response
at every original primitive root state. -/
theorem representative_along_projected_sequence (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    {start leg : Diagram (Observed visible)}
    (projection : ProjectsTo (ordinaryProjection original visible) start)
    (moves : SCMMarkTransfer.MarkSequence start leg) :
    Nonempty (Representative original visible leg) := by
  obtain ⟨newGraph, transported, exactProjection, sameFull⟩ :=
    SCMMarkTransfer.sequence_transfer original visible projection moves
  have sourceCompatible : CompatibleWith leg (ordinaryProjection transported visible) :=
    ⟨SCMMarkTransfer.ordinary_projection_acyclic transported visible, ordinary_symmetric transported,
      ordinary_irreflexive transported, exactProjection⟩
  obtain ⟨completed, included, maximal, group, covered⟩ :=
    maximal_compatible_cover_of_projection transported visible vertices (CompatibleWith leg) sourceCompatible
  let ranked := rankedCompletion transported exactProjection maximal.1
  have retainedArrow (p x : Observed visible) :
      ObservedParent newGraph visible p x → ranked.parent p x :=
    fun edge => included.1 edge
  let representative := groupedCliqueSCM transported ranked completed.bidirected retainedArrow group covered
  refine ⟨⟨completed, maximal, ranked, fun _ _ => Iff.rfl, group, representative,
    fun _ _ => Iff.rfl, ?_⟩⟩
  intro state hard x
  exact (grouped_hard_eq_full transported visible group (fun K node => K.val node) covered
    ranked retainedArrow state hard x).trans (sameFull state (liftHard visible hard) x.val)

theorem representative_along_sequence (original : RootSCM Value RootValue graph)
    (visible : Full → Prop) (vertices : Enumerated (Observed visible))
    (leg : Diagram (Observed visible))
    (moves : SCMMarkTransfer.MarkSequence (inducedMAG original visible) leg) :
    Nonempty (Representative original visible leg) :=
  representative_along_projected_sequence original visible vertices
    (projectsTo_maximal_projection (ordinaryProjection original visible)) moves

theorem representative_natural (original : RootSCM Value RootValue graph) (visible : Full → Prop)
    {leg : Diagram (Observed visible)} (final : Representative original visible leg)
    (state : RootState RootValue) {n : Nat} (plan : WorldPlan (ObservedValue Value visible) n)
    (world : Fin n) (x : Observed visible) :
    runWorld (runHard final.scm.toModel (groupState final.group state)) plan world x =
      runWorld (evalFullObservedHard original visible state) plan world x :=
  hard_response_agreement_implies_world_agreement _ _ (final.equalHard state) plan world x

/-- The complete response table is retained as an event-law pushforward. -/
theorem representative_response_law {Weight : Type r}
    (original : RootSCM Value RootValue graph) (visible : Full → Prop)
    {leg : Diagram (Observed visible)} (final : Representative original visible leg)
    (mass : EventMass (RootState RootValue) Weight) :
    pushforward (pushforward mass (groupState final.group)) (runHard final.scm.toModel) =
      pushforward mass (evalFullObservedHard original visible) := by
  funext event
  unfold pushforward
  apply congrArg mass
  funext state
  exact congrArg event (funext (fun hard => funext (final.equalHard state hard)))

theorem representative_nested_event_mass {Weight : Type r}
    (original : RootSCM Value RootValue graph) (visible : Full → Prop)
    {leg : Diagram (Observed visible)} (final : Representative original visible leg)
    (mass : EventMass (RootState RootValue) Weight) {n : Nat}
    (plan : WorldPlan (ObservedValue Value visible) n)
    (atoms : List (WorldAtom (ObservedValue Value visible) n)) :
    pushforward mass (groupState final.group) (fun grouped =>
      worldEventHolds (runWorld (runHard final.scm.toModel grouped) plan) atoms) =
    mass (fun state => worldEventHolds (runWorld (evalFullObservedHard original visible state) plan) atoms) := by
  unfold pushforward
  apply congrArg mass
  funext state
  exact propext (hard_response_agreement_implies_event_agreement _ _ (final.equalHard state) plan atoms)

theorem representative_roots_independent {Weight : Type r} [Mul Weight]
    {original : RootSCM Value RootValue graph} {leg : Diagram (Observed visible)}
    (final : Representative original visible leg)
    (mass : EventMass (RootState RootValue) Weight)
    (independent : ∀ left right : Root → Prop, (∀ root, left root → ¬ right root) →
      Independent mass (restrictBlock left) (restrictBlock right))
    (left right : MaximalClique final.completed.bidirected → Prop)
    (disjoint : ∀ clique, left clique → ¬ right clique) :
    Independent (pushforward mass (groupState final.group)) (restrictBlock left) (restrictBlock right) :=
  grouped_root_blocks_independent final.group mass independent left right disjoint

def allObserved : V → Prop := fun _ => True

/-- Applying the full-DAG projection to the representative uses a new
all-observed subtype. This theorem compares the actual edges via its
canonical label injection. -/
theorem representative_ordinary_edges
    {original : RootSCM Value RootValue graph} {leg : Diagram (Observed visible)}
    (final : Representative original visible leg) (vertices : Enumerated (Observed visible))
    (x y : Observed visible) :
    let projected := ordinaryProjection final.scm allObserved
    (projected.directed ⟨x, trivial⟩ ⟨y, trivial⟩ ↔ final.completed.directed x y) ∧
      (projected.bidirected ⟨x, trivial⟩ ⟨y, trivial⟩ ↔ final.completed.bidirected x y) := by
  obtain ⟨dir, bi⟩ := maximal_clique_expansion_projection final.completed.bidirected vertices
    final.maximal.1.symmetric final.maximal.1.irreflexive final.scm final.exactScope x y
  exact ⟨dir.trans (final.exactDirected x y), bi⟩

abbrev AllObserved (V : Type) := Observed (allObserved (V := V))

def byOriginalLabels (diagram : Diagram V) : Diagram (AllObserved V) :=
  ⟨fun x y => diagram.directed x.val y.val, fun x y => diagram.bidirected x.val y.val⟩

private theorem ancestry_lift_to_all_observed (diagram : Diagram V) {x y : V}
    (reaches : Ancestor diagram.directed x y) :
    Ancestor (byOriginalLabels diagram).directed ⟨x, trivial⟩ ⟨y, trivial⟩ := by
  induction reaches with
  | refl => exact .refl _
  | tail _ step ih => exact .tail ih step

private theorem ancestry_original_labels_iff (diagram : Diagram V) (x y : AllObserved V) :
    Ancestor (byOriginalLabels diagram).directed x y ↔ Ancestor diagram.directed x.val y.val := by
  constructor
  · intro reaches
    induction reaches with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih step
  · exact ancestry_lift_to_all_observed diagram

private theorem mapped_collider_path {A B : Type} {graph : Diagram A} {target : Diagram B}
    (map : A → B) (injective : ∀ ⦃a b⦄, map a = map b → a = b)
    (preservesEdge : ∀ x a y b, markedEdge graph x a y b → markedEdge target (map x) a (map y) b)
    {allowed : A → Prop} {allowedImage : B → Prop}
    (preservesAllowed : ∀ x, allowed x → allowedImage (map x))
    {x y : A} {a b : Bool} {inside : List A}
    (path : ColliderPath graph allowed x a y b inside) :
    ColliderPath target allowedImage (map x) a (map y) b (inside.map map) := by
  induction path with
  | single different edge =>
    exact .single (fun same => different (injective same)) (preservesEdge _ _ _ _ edge)
  | @prepend start next stop internal a b different final fresh edge atNext _ ih =>
    have freshImage : map start ∉ List.map map internal := by
      intro contains
      obtain ⟨x, mem, same⟩ := List.mem_map.mp contains
      exact fresh ((injective same) ▸ mem)
    exact .prepend (fun same => different (injective same)) (fun same => final (injective same))
      freshImage (preservesEdge _ _ _ _ edge) (preservesAllowed _ atNext) ih

private theorem adjacency_original_labels_iff (diagram : Diagram V) (x y : AllObserved V) :
    projectedAdj (byOriginalLabels diagram) x y ↔ projectedAdj diagram x.val y.val := by
  constructor
  · rintro ⟨a, b, inside, path⟩
    have projected := mapped_collider_path (target := diagram) (fun x : AllObserved V => x.val)
      (fun _ _ eq => Subtype.ext eq) (fun _ _ _ _ edge => edge)
      (allowedImage := EndpointAncestor diagram x.val y.val)
      (fun v active => active.imp (ancestry_original_labels_iff diagram v x).mp
        (ancestry_original_labels_iff diagram v y).mp) path
    exact ⟨a, b, _, projected⟩
  · rintro ⟨a, b, inside, path⟩
    let labelled (z : V) : AllObserved V := ⟨z, trivial⟩
    have projected := mapped_collider_path (target := byOriginalLabels diagram) labelled
      (fun _ _ eq => congrArg Subtype.val eq) (fun _ _ _ _ edge => edge)
      (allowedImage := EndpointAncestor (byOriginalLabels diagram) x y)
      (fun z active => active.imp (ancestry_original_labels_iff diagram (labelled z) x).mpr
        (ancestry_original_labels_iff diagram (labelled z) y).mpr) path
    exact ⟨a, b, _, projected⟩

private theorem projects_to_original_labels {diagram mag : Diagram V} (projection : ProjectsTo diagram mag) :
    ProjectsTo (byOriginalLabels diagram) (byOriginalLabels mag) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    exact (adjacency_original_labels_iff diagram x y).trans (projection.adjacency x.val y.val)
  · intro x y
    exact (and_congr (adjacency_original_labels_iff diagram x y)
      (ancestry_original_labels_iff diagram x y)).trans (projection.directed x.val y.val)
  · intro x y
    exact (and_congr (adjacency_original_labels_iff diagram x y)
      (and_congr (not_congr (ancestry_original_labels_iff diagram x y))
        (not_congr (ancestry_original_labels_iff diagram y x)))).trans (projection.bidirected x.val y.val)

/-- Transport marked projection along the canonical all-observed labeling. -/
theorem projectsTo_byOriginalLabels {diagram mag : Diagram V} (projection : ProjectsTo diagram mag) :
    ProjectsTo (byOriginalLabels diagram) (byOriginalLabels mag) :=
  projects_to_original_labels projection

theorem representative_projects_to_LEG
    {original : RootSCM Value RootValue graph} {leg : Diagram (Observed visible)}
    (final : Representative original visible leg) (vertices : Enumerated (Observed visible)) :
    ProjectsTo (ordinaryProjection final.scm allObserved) (byOriginalLabels leg) := by
  let actual := ordinaryProjection final.scm allObserved
  let wanted := byOriginalLabels final.completed
  have directedEq : actual.directed = wanted.directed := by
    funext x y
    exact propext (representative_ordinary_edges final vertices x.val y.val).1
  have bidirectedEq : actual.bidirected = wanted.bidirected := by
    funext x y
    exact propext (representative_ordinary_edges final vertices x.val y.val).2
  have exactDiagram : actual = wanted := by
    refine (show Diagram.mk actual.directed actual.bidirected =
      Diagram.mk wanted.directed wanted.bidirected from ?_)
    rw [directedEq, bidirectedEq]
  change ProjectsTo actual (byOriginalLabels leg)
  rw [exactDiagram]
  exact projects_to_original_labels final.maximal.1.projects

/-- The representative promoted full DAG has exactly the supplied LEG's
induced MAG, with its original observed labels. -/
theorem representative_induced_MAG
    {original : RootSCM Value RootValue graph} {leg : Diagram (Observed visible)}
    (final : Representative original visible leg) (vertices : Enumerated (Observed visible))
    (x y : Observed visible) :
    let mag := inducedMAG final.scm allObserved
    (mag.directed ⟨x, trivial⟩ ⟨y, trivial⟩ ↔ leg.directed x y) ∧
      (mag.bidirected ⟨x, trivial⟩ ⟨y, trivial⟩ ↔ Spouses leg x y) := by
  have exactProjection := representative_projects_to_LEG final vertices
  exact ⟨exactProjection.directed ⟨x, trivial⟩ ⟨y, trivial⟩,
    exactProjection.bidirected ⟨x, trivial⟩ ⟨y, trivial⟩⟩

#print axioms representative_along_sequence
#print axioms representative_response_law
#print axioms representative_nested_event_mass
#print axioms representative_roots_independent
#print axioms representative_ordinary_edges
#print axioms representative_induced_MAG

end CtfLean.LEGResponseRepresentation
