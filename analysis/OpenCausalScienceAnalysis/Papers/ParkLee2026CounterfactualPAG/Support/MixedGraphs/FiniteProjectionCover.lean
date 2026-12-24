import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.ObservedProjection

/-!
# Finite compatible extensions and maximal-clique placement

The finite choices in PAG `prop:general-finite-representation` do not need a
bound on full DAG size or on the root state spaces. A compatible ordinary
observed diagram can be enlarged to a maximal compatible diagram. The
scopes of its roots fit in maximal bidirected cliques of the enlargement.
The premise that this ordinary projection is in the required compatibility
class is explicit.
-/

namespace CtfLean.FiniteProjectionCover

open BowDownward FiniteExogenous HiddenElimination ObservedProjection

universe u v s

private theorem enumerate_image {A : Type u} {B : Type v} (source : Enumerated A)
    (f : A → B) (surjective : ∀ b, ∃ a, f a = b) : Enumerated B := by
  obtain ⟨entries, all⟩ := source
  refine ⟨entries.map f, fun b => ?_⟩
  obtain ⟨a, eq⟩ := surjective b
  exact List.mem_map.mpr ⟨a, all a, eq⟩

private theorem enumerate_subtype {A : Type u} (source : Enumerated A) (keep : A → Prop) :
    Enumerated (Subtype keep) := by
  classical
  obtain ⟨entries, all⟩ := source
  let encode (entry : A) : Option (Subtype keep) :=
    if valid : keep entry then some ⟨entry, valid⟩ else none
  refine ⟨entries.filterMap encode, fun elt => ?_⟩
  exact List.mem_filterMap.mpr ⟨elt.val, all elt.val, by
    simp only [encode, dite_eq_left elt.property]⟩

private theorem bool_enumerated : Enumerated Bool :=
  ⟨[false, true], fun b => by cases b <;> simp⟩

private theorem predicate_enumerated {A : Type u} (source : Enumerated A) :
    Enumerated (A → Prop) := by
  classical
  apply enumerate_image (enumerated_pi source (fun _ => bool_enumerated) (fun _ => false))
    (fun f v => f v = true)
  intro P
  refine ⟨fun v => decide (P v), ?_⟩
  funext v
  exact decide_eq_true_eq

/-- Finiteness of every directed-bidirected diagram type on an enumerated
observed vertex set. Compatibility and acyclicity can be filtered afterward. -/
theorem diagram_enumerated {V : Type} (variables : Enumerated V) : Enumerated (Diagram V) := by
  classical
  have rowFinite := enumerated_pi variables (fun _ => bool_enumerated) (fun _ => false)
  have matrices : Enumerated (V → V → Bool) :=
    enumerated_pi variables (fun _ => rowFinite) (fun _ _ => false)
  have pairs : Enumerated (Bool → V → V → Bool) :=
    enumerated_pi bool_enumerated (fun _ => matrices) (fun _ _ _ => false)
  let encode (flags : Bool → V → V → Bool) : Diagram V :=
    ⟨fun x y => flags false x y = true, fun x y => flags true x y = true⟩
  apply enumerate_image pairs encode
  rintro ⟨directed, bidirected⟩
  refine ⟨fun kind x y => if kind then decide (bidirected x y) else decide (directed x y), ?_⟩
  unfold encode
  congr 1 <;> funext x y <;> exact decide_eq_true_eq

/-- There is a maximal element above any supplied member of a finite preorder. -/
theorem maximal_extension {A : Type u} (universeList : Enumerated A)
    (le : A → A → Prop) (refl : ∀ a, le a a)
    (trans : ∀ {a b c}, le a b → le b c → le a c) (start : A) :
    ∃ final, le start final ∧ ∀ other, le final other → le other final := by
  classical
  obtain ⟨entries, every⟩ := universeList
  have extend (candidates : List A) : ∃ best, le start best ∧
      ∀ other ∈ candidates, le best other → le other best := by
    induction candidates with
    | nil => exact ⟨start, refl start, fun _ impossible => (List.not_mem_nil impossible).elim⟩
    | cons next rest ih =>
      obtain ⟨best, above, maximal⟩ := ih
      by_cases improves : le best next
      · refine ⟨next, trans above improves, ?_⟩
        intro other member dominates
        rcases List.mem_cons.mp member with rfl | later
        · exact refl _
        · exact trans (maximal other later (trans improves dominates)) improves
      · refine ⟨best, above, ?_⟩
        intro other member dominates
        rcases List.mem_cons.mp member with rfl | later
        · exact (improves dominates).elim
        · exact maximal other later dominates
  obtain ⟨best, extension, maximal⟩ := extend entries
  exact ⟨best, extension, fun other dominates => maximal other (every other) dominates⟩

def Includes {V : Type} (small large : Diagram V) : Prop :=
  Subrel small.directed large.directed ∧ Subrel small.bidirected large.bidirected

def MaximalCompatible {V : Type} (compatible : Diagram V → Prop) (g : Diagram V) : Prop :=
  compatible g ∧ ∀ other, compatible other → Includes g other → Includes other g

/-- Extend a compatible diagram to an inclusion-maximal compatible one.
The compatibility predicate can be restricted to one specified MAG or to a
whole supplied equivalence class. -/
theorem compatible_maximal_extension {V : Type} (variables : Enumerated V)
    (compatible : Diagram V → Prop) (start : Diagram V) (allowed : compatible start) :
    ∃ full, Includes start full ∧ MaximalCompatible compatible full := by
  let candidates := enumerate_subtype (diagram_enumerated variables) compatible
  let incl (a b : Subtype compatible) := Includes a.val b.val
  have reflexive (a : Subtype compatible) : incl a a := ⟨fun _ _ h => h, fun _ _ h => h⟩
  have transitive {a b c : Subtype compatible} (ab : incl a b) (bc : incl b c) : incl a c :=
    ⟨fun _ _ edge => bc.1 (ab.1 edge), fun _ _ edge => bc.2 (ab.2 edge)⟩
  obtain ⟨best, contains, maximal⟩ :=
    maximal_extension candidates incl reflexive transitive ⟨start, allowed⟩
  exact ⟨best.val, contains, best.property, fun other valid covers => maximal ⟨other, valid⟩ covers⟩

def Clique {V : Type} (bidirected : Rel V) (vertices : V → Prop) : Prop :=
  ∀ x y, x ≠ y → vertices x → vertices y → bidirected x y

def IsMaximalClique {V : Type} (bidirected : Rel V) (vertices : V → Prop) : Prop :=
  Clique bidirected vertices ∧
    ∀ other, Clique bidirected other → (∀ x, vertices x → other x) → (∀ x, other x → vertices x)

abbrev MaximalClique {V : Type} (bidirected : Rel V) := Subtype (IsMaximalClique bidirected)

theorem maximal_cliques_enumerated {V : Type} (variables : Enumerated V) (bidirected : Rel V) :
    Enumerated (MaximalClique bidirected) :=
  enumerate_subtype (predicate_enumerated variables) (IsMaximalClique bidirected)

/-- Even a singleton clique, or an empty scope, fits in a maximal clique. -/
theorem clique_maximal_extension {V : Type} (variables : Enumerated V) (bidirected : Rel V)
    (scope : V → Prop) (clique : Clique bidirected scope) :
    ∃ bigger : MaximalClique bidirected, ∀ x, scope x → bigger.val x := by
  let candidates := enumerate_subtype (predicate_enumerated variables) (Clique bidirected)
  let incl (a b : Subtype (Clique bidirected)) := ∀ x, a.val x → b.val x
  have reflexive (a : Subtype (Clique bidirected)) : incl a a := fun _ h => h
  have transitive {a b c : Subtype (Clique bidirected)} (ab : incl a b) (bc : incl b c) :
      incl a c := fun x h => bc x (ab x h)
  obtain ⟨best, above, maximal⟩ :=
    maximal_extension candidates incl reflexive transitive ⟨scope, clique⟩
  exact ⟨⟨best.val, best.property, fun other valid h => maximal ⟨other, valid⟩ h⟩, above⟩

/-- A latent root for each maximal clique recovers exactly the pairwise
bidirected incidences of a symmetric diagram on distinct vertices. -/
theorem same_maximal_clique_iff_bidirected {V : Type} (variables : Enumerated V)
    (bidirected : Rel V) (symmetric : ∀ x y, bidirected x y → bidirected y x)
    (x y : V) (different : x ≠ y) :
    (∃ clique : MaximalClique bidirected, clique.val x ∧ clique.val y) ↔ bidirected x y := by
  constructor
  · rintro ⟨K, xIn, yIn⟩
    exact K.property.1 x y different xIn yIn
  · intro edge
    let endpoints (v : V) := v = x ∨ v = y
    have formsClique : Clique bidirected endpoints := by
      rintro a b distinct (rfl | rfl) (rfl | rfl)
      · exact (distinct rfl).elim
      · exact edge
      · exact symmetric _ _ edge
      · exact (distinct rfl).elim
    obtain ⟨K, includes⟩ := clique_maximal_extension variables bidirected endpoints formsClique
    exact ⟨K, includes x (Or.inl rfl), includes y (Or.inr rfl)⟩

variable {Full Root : Type} {Value : Full → Type v} {RootValue : Root → Type s}
variable {graph : WorldTerms.Graph Full}

/-- Place each primitive root in one maximal clique of any compatible
directed-bidirected enlargement of the ordinary projection. This choice
can be used directly by HiddenElimination.groupedLocalModel. -/
theorem maximal_compatible_cover_of_projection
    (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (vertices : Enumerated (Observed visible)) (compatible : Diagram (Observed visible) → Prop)
    (allowed : compatible (ordinaryProjection scm visible)) :
    ∃ full, Includes (ordinaryProjection scm visible) full ∧ MaximalCompatible compatible full ∧
      ∃ group : Root → MaximalClique full.bidirected,
        ∀ root x, ProjectedRoot scm visible root x → (group root).val x := by
  obtain ⟨full, includes, maximal⟩ :=
    compatible_maximal_extension vertices compatible (ordinaryProjection scm visible) allowed
  have containing (root : Root) :
      ∃ clique : MaximalClique full.bidirected,
        ∀ x, ProjectedRoot scm visible root x → clique.val x :=
    clique_maximal_extension vertices full.bidirected (ProjectedRoot scm visible root)
      (fun _ _ different withinFirst withinLast =>
        includes.2 (projected_root_scope_clique scm visible root different withinFirst withinLast))
  exact ⟨full, includes, maximal, fun root => Classical.choose (containing root),
    fun root => Classical.choose_spec (containing root)⟩

private theorem all_observed_route_trivial {V : Type} {graph : WorldTerms.Graph V} {x y : V}
    (route : HiddenRoute graph (fun _ => True) x y) : x = y := by
  cases route with
  | here => rfl
  | prepend _ unobserved _ => exact (unobserved trivial).elim

private theorem all_observed_root_scope {V : Type} {Value : V → Type v} {graph : WorldTerms.Graph V}
    {bidirected : Rel V} {RootValue : MaximalClique bidirected → Type s}
    (scm : RootSCM Value RootValue graph) (clique : MaximalClique bidirected) (x : V) :
    ProjectedRoot scm (fun _ => True) clique ⟨x, trivial⟩ ↔ scm.scope clique x := by
  constructor
  · rintro ⟨cursor, suffix, edge⟩
    have same : cursor = x := all_observed_route_trivial suffix
    exact same ▸ edge
  · intro edge
    exact ⟨x, .here x, edge⟩

/-- Expanding a diagram by one root per maximal bidirected clique recovers
the exact ordinary projection. This holds for any mechanisms with those
listed scopes, including unused incidences and empty groups. -/
theorem maximal_clique_expansion_projection {V : Type} {Value : V → Type v}
    {graph : WorldTerms.Graph V} (bidirected : Rel V) (variables : Enumerated V)
    (symmetric : ∀ x y, bidirected x y → bidirected y x) (noLoops : ∀ x, ¬ bidirected x x)
    {RootValue : MaximalClique bidirected → Type s} (scm : RootSCM Value RootValue graph)
    (scope : ∀ clique x, scm.scope clique x ↔ clique.val x) (x y : V) :
    let projection := ordinaryProjection scm (fun _ => True)
    let a : Observed (fun (_ : V) => True) := ⟨x, trivial⟩
    let b : Observed (fun (_ : V) => True) := ⟨y, trivial⟩
    (projection.directed a b ↔ graph.parent x y) ∧
      (projection.bidirected a b ↔ bidirected x y) := by
  dsimp only
  constructor
  · constructor
    · rintro ⟨cursor, route, parent⟩
      have same : cursor = y := all_observed_route_trivial route
      exact same ▸ parent
    · intro parent
      exact ⟨y, .here y, parent⟩
  · constructor
    · rintro ⟨different, common, left, right, hidden, first, last, _⟩
      cases common with
      | inl v => exact (hidden trivial).elim
      | inr clique =>
        have actualDifferent : x ≠ y := fun e => different (Subtype.ext e)
        have scopeAt (z : V)
            (path : HiddenRoute (promotedGraph scm) (promotedVisible (fun _ => True))
              (.inr clique) (.inl z)) : clique.val z :=
          (scope clique z).mp ((all_observed_root_scope scm clique z).mp
            ((projected_root_iff_promoted_route scm (fun _ => True) clique ⟨z, trivial⟩).mpr path))
        exact clique.property.1 x y actualDifferent (scopeAt x first.route) (scopeAt y last.route)
    · intro edge
      have different : x ≠ y := by
        intro same
        subst y
        exact noLoops x edge
      obtain ⟨clique, first, last⟩ :=
        (same_maximal_clique_iff_bidirected variables bidirected symmetric x y different).mpr edge
      exact shared_root_gives_simple_fork scm (fun _ => True) clique
        (fun eq => different (congrArg Subtype.val eq))
        ((all_observed_root_scope scm clique x).mpr ((scope clique x).mpr first))
        ((all_observed_root_scope scm clique y).mpr ((scope clique y).mpr last))

#print axioms maximal_extension
#print axioms diagram_enumerated
#print axioms compatible_maximal_extension
#print axioms same_maximal_clique_iff_bidirected
#print axioms maximal_compatible_cover_of_projection
#print axioms maximal_clique_expansion_projection

end CtfLean.FiniteProjectionCover
