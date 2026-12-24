import MecLean.Common.MAG
import MecLean.Common.SCM
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.ProjectionMSeparation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.LEGResponseRepresentation

/-!
# Bridge between the `Mec` and `CtfLean` graph models

The public `MecLean.Common` model (`Mec.ADMG n`: Boolean matrices on `Fin n`) and the
shared CTF model (`CtfLean.BowDownward.Diagram V`: directed and bidirected relations) state
m-separation, ancestry, maximality, latent projection and Markov equivalence differently.
`diagram G` reads a Mec ADMG as a CtfLean diagram; the theorems below identify the notions.

* `anc_iff`: Mec ancestry is CtfLean ancestry.
* `mconn_iff`: Mec m-connection (simple routes, `Mec.MConn`) is CtfLean m-connection
  (`CtfLean.MSeparation.MConnected`: simple marked walks) with endpoints outside the set;
  only symmetry of the bidirected edges is assumed.
* `insep_iff_projectedAdj`: for a well-formed ADMG, two vertices are inseparable (no set of
  other vertices m-separates them, `Mec.ADMG.Insep`) exactly when they are joined by an
  inducing path (`CtfLean.BowDownward.projectedAdj`); this is the inducing-path theorem
  (Verma–Pearl; Richardson–Spirtes 2002, Thm. 4.2), obtained from the CtfLean proofs that an
  active path at the ancestral separator is an inducing path
  (`active_at_ancestor_separator_iff`) and that maximal projection preserves m-connection
  (`maximal_projection_mconnection_iff`).
* `isMAG_iff_baseMAG`, `markovEquiv_iff`, `mec_iff`: MAGs and Markov equivalence.
* `projectsTo_mag`, `compatibleWith_mag`: the Mec induced MAG `G.mag` (defined by
  inseparability and ancestry) is the CtfLean maximal projection of `diagram G`.
-/

namespace LabLean.Bridge.MecCtf

open Mec
open CtfLean.BowDownward CtfLean.LatentProjection CtfLean.MSeparation
  CtfLean.MaximalProjectionCompletion CtfLean.MAGMarkExtension
  CtfLean.ProjectionMSeparation CtfLean.LEGResponseRepresentation

variable {n : ℕ}

/-- A Mec ADMG as a CtfLean diagram. -/
def diagram (G : ADMG n) : Diagram (Fin n) :=
  ⟨fun i j => G.dir i j = true, fun i j => G.bi i j = true⟩

/-! ## Ancestry -/

/-- Mec ancestry is CtfLean ancestry of the same diagram. -/
theorem anc_iff {G : ADMG n} {a b : Fin n} :
    G.Anc a b ↔ Ancestor (diagram G).directed a b := by
  constructor
  · intro h
    unfold ADMG.Anc Reach at h
    induction h with
    | refl => exact .refl _
    | tail _ step ih => exact .tail ih step.1
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ edge ih => exact Relation.ReflTransGen.tail ih ⟨edge, Finset.notMem_empty _⟩

theorem acyclic_of_wf {G : ADMG n} (hG : G.WF) : Acyclic (diagram G) := by
  intro _ _ edge back
  exact hG.acyclic edge (anc_iff.mpr back)

/-! ## m-connection -/

namespace Route

/-- The vertices strictly between the start and the end of a route after its first step. -/
def interior : Fin n → Route n → List (Fin n)
  | _, [] => []
  | v, (_, w) :: r => v :: interior w r

theorem verts_eq_interior : ∀ (v : Fin n) (r : Route n),
    Mec.Route.verts v r = interior v r ++ [Mec.Route.last v r]
  | _, [] => rfl
  | v, (_, w) :: r => by
    simp only [Mec.Route.verts, interior, Mec.Route.last, List.cons_append]
    rw [verts_eq_interior w r]

/-- The near mark of the first step. -/
def firstNear : Route n → Bool
  | [] => false
  | (k, _) :: _ => k.headNear

end Route

theorem markedEdge_of_ok {G : ADMG n} {x v : Fin n} {k : EK} (h : k.ok G x v = true) :
    markedEdge (diagram G) x k.headNear v k.headFar := by
  cases k with
  | fwd => exact .inl ⟨rfl, rfl, h⟩
  | bwd => exact .inr (.inl ⟨rfl, rfl, h⟩)
  | bi => exact .inr (.inr ⟨rfl, rfl, .inl h⟩)

theorem ok_of_markedEdge {G : ADMG n} (hbi : ∀ i j, G.bi i j = G.bi j i) {x y : Fin n}
    {a b : Bool} (edge : markedEdge (diagram G) x a y b) :
    ∃ k : EK, k.ok G x y = true ∧ k.headNear = a ∧ k.headFar = b := by
  rcases edge with ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h | h⟩
  · exact ⟨.fwd, h, rfl, rfl⟩
  · exact ⟨.bwd, h, rfl, rfl⟩
  · exact ⟨.bi, h, rfl, rfl⟩
  · exact ⟨.bi, (hbi x y).trans h, rfl, rfl⟩

theorem activeAt_iff {G : ADMG n} {S : Finset (Fin n)} {v : Fin n} {i o : Bool} :
    ActiveAt (diagram G) (· ∈ S) v i o ↔
      ((if i = true ∧ o = true then decide (∃ s ∈ S, G.Anc v s) else !decide (v ∈ S)) = true) := by
  unfold ActiveAt AncestorOfCondition
  cases i <;> cases o <;> simp [anc_iff]

/-- A valid active route after a first step `x → v` gives a marked active walk. -/
theorem walk_of_route {G : ADMG n} {S : Finset (Fin n)} :
    ∀ (r : Route n) (x v : Fin n) (k : EK), k.ok G x v = true → Mec.Route.valid G v r = true →
      Mec.Route.active (fun v => decide (v ∈ S)) (fun v => decide (∃ s ∈ S, G.Anc v s))
        k.headFar v r = true →
      ∃ b, MixedWalk (diagram G) (ActiveAt (diagram G) (· ∈ S)) x k.headNear
        (Mec.Route.last v r) b (Route.interior v r)
  | [], x, v, k, ok, _, _ => ⟨k.headFar, .edge (markedEdge_of_ok ok)⟩
  | (k', w) :: r, x, v, k, ok, valid, active => by
    simp only [Mec.Route.valid, Bool.and_eq_true] at valid
    simp only [Mec.Route.active, Bool.and_eq_true] at active
    obtain ⟨b, rest⟩ := walk_of_route r v w k' valid.1 valid.2 active.2
    exact ⟨b, .prepend (markedEdge_of_ok ok) (activeAt_iff.mpr active.1) rest⟩

/-- A marked active walk gives a valid active route with the same vertices. -/
theorem route_of_walk {G : ADMG n} (hbi : ∀ i j, G.bi i j = G.bi j i) {S : Finset (Fin n)}
    {x y : Fin n} {a b : Bool} {inside : List (Fin n)}
    (walk : MixedWalk (diagram G) (ActiveAt (diagram G) (· ∈ S)) x a y b inside) :
    ∃ p : Route n, p ≠ [] ∧ Mec.Route.valid G x p = true ∧ Mec.Route.last x p = y ∧
      Mec.Route.verts x p = x :: (inside ++ [y]) ∧ Route.firstNear p = a ∧
      Mec.Route.activeFrom (fun v => decide (v ∈ S)) (fun v => decide (∃ s ∈ S, G.Anc v s)) p
        = true := by
  induction walk with
  | edge mark =>
    obtain ⟨k, ok, near, _⟩ := ok_of_markedEdge hbi mark
    refine ⟨[(k, _)], by simp, ?_, rfl, rfl, near, ?_⟩
    · simp [Mec.Route.valid, ok]
    · simp [Mec.Route.activeFrom, Mec.Route.active]
  | @prepend x y z a incoming outgoing b rest mark allowed _ ih =>
    obtain ⟨k, ok, near, far⟩ := ok_of_markedEdge hbi mark
    obtain ⟨q, nonempty, valid, last, verts, first, active⟩ := ih
    obtain ⟨⟨k', w⟩, q', rfl⟩ := List.exists_cons_of_ne_nil nonempty
    refine ⟨(k, y) :: (k', w) :: q', by simp, ?_, ?_, ?_, near, ?_⟩
    · simp only [Mec.Route.valid, Bool.and_eq_true]
      exact ⟨ok, by simpa [Mec.Route.valid] using valid⟩
    · simpa [Mec.Route.last] using last
    · rw [show Mec.Route.verts x ((k, y) :: (k', w) :: q') =
          x :: Mec.Route.verts y ((k', w) :: q') from rfl, verts, List.cons_append]
    · simp only [Route.firstNear] at first
      simp only [Mec.Route.activeFrom, Mec.Route.active, Bool.and_eq_true] at active ⊢
      refine ⟨?_, active⟩
      rw [far, first]
      exact activeAt_iff.mp allowed

/-- **Mec m-connection is CtfLean m-connection.**  `MConn G S a b` holds exactly when the
endpoints lie outside `S` and `diagram G` has a simple active marked walk between them
given membership in `S`.  Only the symmetry of the bidirected edges is assumed. -/
theorem mconn_iff {G : ADMG n} (hbi : ∀ i j, G.bi i j = G.bi j i) {S : Finset (Fin n)}
    {a b : Fin n} :
    MConn G S a b ↔ a ∉ S ∧ b ∉ S ∧ MConnected (diagram G) (· ∈ S) a b := by
  constructor
  · rintro ⟨ha, hb, p, nonempty, simple, valid, last, active⟩
    refine ⟨ha, hb, ?_⟩
    obtain ⟨⟨k, v⟩, r, rfl⟩ := List.exists_cons_of_ne_nil nonempty
    simp only [Mec.Route.valid, Bool.and_eq_true] at valid
    simp only [Mec.Route.activeFrom] at active
    obtain ⟨c, walk⟩ := walk_of_route r a v k valid.1 valid.2 active
    simp only [Mec.Route.last] at last
    rw [last] at walk
    refine ⟨k.headNear, c, Route.interior v r, walk, ?_⟩
    have shape : Mec.Route.verts a ((k, v) :: r) = a :: (Route.interior v r ++ [b]) := by
      rw [Mec.Route.verts, Route.verts_eq_interior, last]
    rwa [shape] at simple
  · rintro ⟨ha, hb, c, d, inside, walk, simple⟩
    obtain ⟨p, nonempty, valid, last, verts, _, active⟩ := route_of_walk hbi walk
    exact ⟨ha, hb, p, nonempty, verts ▸ simple, valid, last, active⟩

theorem mconnected_symm {g : Diagram (Fin n)} {condition : Fin n → Prop} {s t : Fin n}
    (h : MConnected g condition s t) : MConnected g condition t s := by
  obtain ⟨a, b, inside, walk, simple⟩ := h
  refine ⟨b, a, inside.reverse, walk.reverse_active, ?_⟩
  have reversed : (s :: (inside ++ [t])).reverse = t :: (inside.reverse ++ [s]) := by simp
  rw [← reversed]
  exact List.nodup_reverse.mpr simple

theorem mconn_symm {G : ADMG n} (hbi : ∀ i j, G.bi i j = G.bi j i) {S : Finset (Fin n)}
    {a b : Fin n} (h : MConn G S a b) : MConn G S b a := by
  obtain ⟨ha, hb, c⟩ := (mconn_iff hbi).mp h
  exact (mconn_iff hbi).mpr ⟨hb, ha, mconnected_symm c⟩

/-! ## Inseparability and inducing paths -/

theorem ancestorSeparator_symm (g : Diagram (Fin n)) (s t : Fin n) :
    AncestorSeparator g s t = AncestorSeparator g t s := by
  funext v
  exact propext ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩, fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

theorem projectedAdj_symm {g : Diagram (Fin n)} {s t : Fin n} (h : projectedAdj g s t) :
    projectedAdj g t s := by
  have connected := (active_at_ancestor_separator_iff g s t).mpr h
  rw [ancestorSeparator_symm] at connected
  exact (active_at_ancestor_separator_iff g t s).mp (mconnected_symm connected)

theorem projectedAdj_ne {g : Diagram (Fin n)} {s t : Fin n} (h : projectedAdj g s t) : s ≠ t := by
  obtain ⟨_, _, _, path⟩ := h
  cases path with
  | single distinct _ => exact distinct
  | prepend _ distinct _ _ _ _ => exact distinct

/-- The maximal projection of a diagram, read from its inducing paths and ancestry. -/
def projection (g : Diagram (Fin n)) : Diagram (Fin n) :=
  ⟨projectedDirected g, projectedBidirected g⟩

theorem projectsTo_projection (g : Diagram (Fin n)) : ProjectsTo g (projection g) := by
  refine ⟨fun s t => ⟨fun adj => ?_, fun graph => ?_⟩, fun _ _ => Iff.rfl,
    fun s t => ⟨fun bi => .inl bi, fun bi => bi.elim id fun back =>
      ⟨projectedAdj_symm back.1, back.2.2, back.2.1⟩⟩⟩
  · by_cases forward : Ancestor g.directed s t
    · exact .inl ⟨adj, forward⟩
    · by_cases backward : Ancestor g.directed t s
      · exact .inr (.inl ⟨projectedAdj_symm adj, backward⟩)
      · exact .inr (.inr (.inl ⟨adj, forward, backward⟩))
  · rcases graph with h | h | h | h
    · exact h.1
    · exact projectedAdj_symm h.1
    · exact h.1
    · exact projectedAdj_symm h.1

theorem mconnected_of_projectedAdj {g : Diagram (Fin n)} (acyclic : Acyclic g)
    {s t : Fin n} (adj : projectedAdj g s t) (condition : Fin n → Prop) :
    MConnected g condition s t := by
  have distinct := projectedAdj_ne adj
  have edge : ∃ a b, markedEdge (projection g) s a t b := by
    by_cases forward : Ancestor g.directed s t
    · exact ⟨false, true, .inl ⟨rfl, rfl, ⟨adj, forward⟩⟩⟩
    · by_cases backward : Ancestor g.directed t s
      · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, ⟨projectedAdj_symm adj, backward⟩⟩)⟩
      · exact ⟨true, true, .inr (.inr ⟨rfl, rfl, .inl ⟨adj, forward, backward⟩⟩)⟩
  obtain ⟨a, b, mark⟩ := edge
  have inProjection : MConnected (projection g) condition s t :=
    ⟨a, b, [], .edge mark, by simp [distinct]⟩
  exact (maximal_projection_mconnection_iff acyclic (projectsTo_projection g) condition s t).mp
    inProjection

/-- The ancestral separator of `s` and `t` as a set of vertices. -/
noncomputable def separatorSet (G : ADMG n) (s t : Fin n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun v => (G.Anc v s ∨ G.Anc v t) ∧ v ≠ s ∧ v ≠ t

theorem mem_separatorSet {G : ADMG n} {s t v : Fin n} :
    v ∈ separatorSet G s t ↔ AncestorSeparator (diagram G) s t v := by
  unfold separatorSet AncestorSeparator EndpointAncestor
  simp [anc_iff]

/-- **Inducing-path theorem.**  In a well-formed ADMG two vertices are inseparable exactly
when an inducing path joins them. -/
theorem insep_iff_projectedAdj {G : ADMG n} (hG : G.WF) {a b : Fin n} :
    G.Insep a b ↔ projectedAdj (diagram G) a b := by
  constructor
  · intro insep
    have connected := insep (separatorSet G a b) (fun h => (mem_separatorSet.mp h).2.1 rfl)
      (fun h => (mem_separatorSet.mp h).2.2 rfl)
    obtain ⟨_, _, active⟩ := (mconn_iff hG.bi_symm).mp connected
    have same : (· ∈ separatorSet G a b) = AncestorSeparator (diagram G) a b :=
      funext fun _ => propext mem_separatorSet
    rw [same] at active
    exact (active_at_ancestor_separator_iff _ a b).mp active
  · intro adj S ha hb
    exact (mconn_iff hG.bi_symm).mpr
      ⟨ha, hb, mconnected_of_projectedAdj (acyclic_of_wf hG) adj _⟩

theorem not_insep_self (G : ADMG n) (a : Fin n) : ¬ G.Insep a a :=
  fun h => not_mconn_self G ∅ a (h ∅ (Finset.notMem_empty a) (Finset.notMem_empty a))

/-! ## MAGs, Markov equivalence and the induced MAG -/

theorem graphAdj_iff {G : ADMG n} (hG : G.WF) {s t : Fin n} :
    GraphAdj (diagram G) s t ↔ G.adj s t = true := by
  unfold GraphAdj Spouses ADMG.adj diagram
  simp only [Bool.or_eq_true]
  rw [hG.bi_symm t s]
  tauto

/-- A well-formed ADMG is a MAG exactly when its diagram is a CtfLean base MAG. -/
theorem isMAG_iff_baseMAG {G : ADMG n} (hG : G.WF) : G.IsMAG ↔ BaseMAG (diagram G) := by
  constructor
  · rintro ⟨_, _, ancestral, maximal⟩
    refine ⟨fun _ _ edge back => hG.acyclic edge (anc_iff.mpr back), ?_, ?_⟩
    · intro s t spouses
      have st : G.bi s t = true := spouses.elim id fun h => (hG.bi_symm s t).trans h
      have ts : G.bi t s = true := (hG.bi_symm t s).trans st
      exact ⟨fun anc => ancestral s t st (anc_iff.mpr anc),
        fun anc => ancestral t s ts (anc_iff.mpr anc)⟩
    · intro s t adj
      apply (graphAdj_iff hG).mpr
      by_contra missing
      obtain ⟨S, hs, ht, separated⟩ := maximal s t (projectedAdj_ne adj)
        (Bool.eq_false_iff.mpr missing)
      exact separated ((insep_iff_projectedAdj hG).mpr adj S hs ht)
  · intro base
    refine ⟨hG, fun i j edge => ⟨?_, ?_⟩, fun i j bi anc => ?_, fun i j _ missing => ?_⟩
    · apply Bool.eq_false_iff.mpr
      intro back
      exact base.acyclic _ _ edge (.tail (.refl _) back)
    · apply Bool.eq_false_iff.mpr
      intro bi
      exact (base.ancestral i j (.inl bi)).1 (.tail (.refl _) edge)
    · exact (base.ancestral i j (.inl bi)).1 (anc_iff.mp anc)
    · by_contra inseparable
      have insep : G.Insep i j := by
        intro S hi hj
        by_contra separated
        exact inseparable ⟨S, hi, hj, separated⟩
      have adj := base.maximal i j ((insep_iff_projectedAdj hG).mp insep)
      rw [(graphAdj_iff hG).mp adj] at missing
      exact Bool.noConfusion missing

/-- Mec Markov equivalence is CtfLean Markov equivalence of the diagrams. -/
theorem markovEquiv_iff {G H : ADMG n} (hG : ∀ i j, G.bi i j = G.bi j i)
    (hH : ∀ i j, H.bi i j = H.bi j i) :
    MarkovEquiv G H ↔ MarkovEquivalent (diagram G) (diagram H) := by
  classical
  constructor
  · intro equiv s t condition _ hs ht
    let S := Finset.univ.filter condition
    have same : (· ∈ S) = condition := funext fun v => propext (by simp [S])
    have hsS : s ∉ S := by simpa [S] using hs
    have htS : t ∉ S := by simpa [S] using ht
    have key := equiv S s t
    rw [mconn_iff hG, mconn_iff hH, same] at key
    simpa [hsS, htS] using key
  · intro equiv S a b
    by_cases ab : a = b
    · subst b
      exact ⟨fun h => (not_mconn_self G S a h).elim, fun h => (not_mconn_self H S a h).elim⟩
    by_cases ha : a ∈ S
    · exact ⟨fun h => (h.1 ha).elim, fun h => (h.1 ha).elim⟩
    by_cases hb : b ∈ S
    · exact ⟨fun h => (h.2.1 hb).elim, fun h => (h.2.1 hb).elim⟩
    rw [mconn_iff hG, mconn_iff hH]
    exact ⟨fun h => ⟨ha, hb, (equiv a b (· ∈ S) ab ha hb).mp h.2.2⟩,
      fun h => ⟨ha, hb, (equiv a b (· ∈ S) ab ha hb).mpr h.2.2⟩⟩

theorem mec_iff {M0 M : ADMG n} (h0 : M0.WF) (hM : M.WF) :
    MEC M0 M ↔ BaseMAG (diagram M) ∧ MarkovEquivalent (diagram M) (diagram M0) := by
  unfold MEC
  rw [isMAG_iff_baseMAG hM, markovEquiv_iff hM.bi_symm h0.bi_symm]

theorem insep_symm {G : ADMG n} (hG : G.WF) {a b : Fin n} (h : G.Insep a b) : G.Insep b a :=
  fun S hb ha => mconn_symm hG.bi_symm (h S ha hb)

/-- The Mec induced MAG of a well-formed ADMG is its CtfLean maximal projection. -/
theorem projectsTo_mag {G : ADMG n} (hG : G.WF) : ProjectsTo (diagram G) (diagram G.mag) := by
  have adjIff (s t : Fin n) : projectedAdj (diagram G) s t ↔ G.Insep s t :=
    (insep_iff_projectedAdj hG).symm
  refine ⟨fun s t => ?_, fun s t => ?_, fun s t => ?_⟩
  · rw [adjIff]
    unfold GraphAdj Spouses diagram ADMG.mag
    simp only [decide_eq_true_eq]
    constructor
    · intro insep
      by_cases forward : G.Anc s t
      · exact .inl ⟨insep, forward⟩
      · by_cases backward : G.Anc t s
        · exact .inr (.inl ⟨insep_symm hG insep, backward⟩)
        · exact .inr (.inr (.inl ⟨insep, forward, backward⟩))
    · rintro (h | h | h | h)
      · exact h.1
      · exact insep_symm hG h.1
      · exact h.1
      · exact insep_symm hG h.1
  · unfold projectedDirected
    rw [adjIff, ← anc_iff]
    unfold diagram ADMG.mag
    simp only [decide_eq_true_eq]
  · unfold projectedBidirected Spouses
    rw [adjIff, ← anc_iff, ← anc_iff]
    unfold diagram ADMG.mag
    simp only [decide_eq_true_eq]
    constructor
    · intro h
      exact .inl h
    · rintro (h | h)
      · exact h
      · exact ⟨insep_symm hG h.1, h.2.2, h.2.1⟩

/-- A well-formed causal diagram is compatible, in the CtfLean sense, with its Mec induced
MAG. -/
theorem compatibleWith_mag {G : ADMG n} (hG : G.WF) :
    CompatibleWith (diagram G.mag) (diagram G) :=
  ⟨acyclic_of_wf hG, fun x y bi => (hG.bi_symm y x).trans bi,
    fun x bi => by
      change G.bi x x = true at bi
      rw [hG.bi_irrefl x] at bi
      exact Bool.noConfusion bi,
    projectsTo_mag hG⟩

end LabLean.Bridge.MecCtf

namespace LabLean.Bridge.MecCtf

open Mec

variable {n : ℕ}

/-! ## Satisfiability of the hypotheses -/

/-- The empty ADMG is well formed (hence has symmetric bidirected edges). -/
theorem wf_witness (n : ℕ) : (⟨fun _ _ => false, fun _ _ => false⟩ : ADMG n).WF :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ h => Bool.noConfusion h⟩

/-- The causal diagram of every mechanism is well formed. -/
theorem wf_diag_witness {X : Fin n → Type} {L : Type} {U : L → Type} [DecidableEq L]
    (M : Mech n X L U) : M.diag.WF := M.diag_wf

end LabLean.Bridge.MecCtf
