import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Bridge.MecCtf.Separation
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Mec.PMG
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.PAGSemanticCircleBuckets
import MecLean.Common.PAG

set_option linter.unusedSectionVars false

/-!
# PAG marks, visibility and pc paths in the `Mec` and `CtfLean` models

The public `Mec.IsPAG P M0` reads a mark of `P` as the mark shared by every MAG of the class
of `M0` (`Mec.pagMark`).  The shared CTF layer quantifies over every CtfLean diagram that is
a base MAG Markov equivalent to the reference (`InvariantHead`, `InvariantTail`).  A CtfLean
diagram may store a bidirected edge in one order only; `ofDiagram` stores both orders, and
`SameMarks` shows that no CtfLean notion used here sees the difference.

* `pag_arrow_iff`, `pag_tail_iff`, `pag_dirEdge_iff`, `pag_biE_iff`, `pag_adj_iff`: the marks,
  definite directed edges, bidirected edges and adjacencies of a PAG are the invariant ones.
* `pag_visible_iff`: the graphical visibility test of the shared PMG layer
  (`Mec.PMGVis.Visible`, collider walks through bidirected edges among the parents of the
  head) is `CtfLean.PAGVisibleColliderTransfer.InvariantVisibility` (simple collider paths with
  invariant marks).  A walk is shortened to a path (`SPath.exists_of_reflTransGen`).
* `pcRel_iff_pcRelated`: the pc relation of the shared PMG layer (`Mec.PMGVis.PCRel`, a walk
  through bidirected edges inside `H`) is `CtfLean.PAGParallelPrefixPc.PcRelated` (a simple
  path whose interior vertices are definite colliders, without visible edges).
* `cc_subset_pc`: Proposition 1 of Jaber, Zhang and Bareinboim (2019) on the `Mec` model: in a
  causal diagram compatible with the PAG, every vertex joined to `t` by a bidirected path inside
  `T` is pc-related to `t` inside `T`.  It is the shared CTF theorem
  `PAGSemanticCircleBuckets.finite_actual_class_districts_in_original_pc` read through the
  bridge.
-/

namespace LabLean.Bridge.MecCtf

open Mec
open CtfLean.BowDownward CtfLean.LatentProjection CtfLean.MSeparation
  CtfLean.LEGResponseRepresentation CtfLean.LEGMarkEquivalence CtfLean.LoyalMAGCompletion
  CtfLean.InvariantMarkBalance CtfLean.InvariantDiscriminatingPrefix
  CtfLean.PAGVisibleColliderTransfer CtfLean.PAGParallelPrefixPc CtfLean.AridInducingPaths

variable {n : ℕ}

/-! ## Simple paths from walks -/

/-- A path with distinct vertices from `x` to `z` whose steps satisfy `C`; the list holds the
interior vertices (the shape of `PcPath`). -/
inductive SPath {α : Type} (C : α → α → Prop) : α → α → List α → Prop
  | single {x z : α} : x ≠ z → C x z → SPath C x z []
  | cons {x y z : α} {mid : List α} : x ≠ y → x ≠ z → x ∉ mid → C x y → SPath C y z mid →
      SPath C x z (y :: mid)

theorem nodup_snoc {α : Type} {b : α} :
    ∀ {l : List α}, l.Nodup → b ∉ l → (l ++ [b]).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  | cons x l ih =>
    intro h hb
    obtain ⟨hx, hl⟩ := List.nodup_cons.mp h
    refine List.nodup_cons.mpr ⟨?_, ih hl fun m => hb (List.mem_cons_of_mem _ m)⟩
    intro m
    rcases List.mem_append.mp m with m | m
    · exact hx m
    · exact hb (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp m).symm))

namespace SPath

variable {α : Type} {C : α → α → Prop}

theorem nodup {x z : α} {mid : List α} (p : SPath C x z mid) : (x :: (mid ++ [z])).Nodup := by
  induction p with
  | single hne _ => simpa using hne
  | cons hxy hxz hxmid _ _ ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact hxy h
    · rcases List.mem_append.mp h with h | h
      · exact hxmid h
      · exact hxz (List.mem_singleton.mp h)

theorem ne_last {x z : α} {mid : List α} (p : SPath C x z mid) : x ≠ z := by
  cases p with
  | single h _ => exact h
  | cons _ h _ _ _ => exact h

theorem firstStep {x z : α} {mid : List α} (p : SPath C x z mid) : C x (mid.headD z) := by
  cases p with
  | single _ h => exact h
  | cons _ _ _ h _ => exact h

/-- One unfolding step, stated without naming the constructor's variables. -/
theorem decompose {x z : α} {mid : List α} (p : SPath C x z mid) :
    (mid = [] ∧ x ≠ z ∧ C x z) ∨
      ∃ y l, mid = y :: l ∧ x ≠ y ∧ x ≠ z ∧ x ∉ l ∧ C x y ∧ SPath C y z l := by
  cases p with
  | single hne step => exact Or.inl ⟨rfl, hne, step⟩
  | cons hxy hxz hxl step rest => exact Or.inr ⟨_, _, rfl, hxy, hxz, hxl, step, rest⟩

theorem target_mem {x z : α} {mid : List α} (p : SPath C x z mid) :
    ∀ y ∈ mid, ∃ w, C w y := by
  induction p with
  | single _ _ => intro y hy; exact absurd hy List.not_mem_nil
  | cons _ _ _ step _ ih =>
    intro y hy
    rcases List.mem_cons.mp hy with e | h
    · subst e
      exact ⟨_, step⟩
    · exact ih y h

theorem suffix {z : α} :
    ∀ {y : α} {mid : List α}, SPath C y z mid → ∀ {x : α}, x ∈ mid → ∃ mid', SPath C x z mid' := by
  intro y mid p
  induction p with
  | single _ _ => intro x hx; exact absurd hx List.not_mem_nil
  | cons _ _ _ _ rest ih =>
    intro x hx
    rcases List.mem_cons.mp hx with e | h
    · subst e
      exact ⟨_, rest⟩
    · exact ih h

/-- A walk between distinct vertices contains a path with the same steps. -/
theorem exists_of_reflTransGen {x z : α} (h : Relation.ReflTransGen C x z) :
    x = z ∨ ∃ mid, SPath C x z mid := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | @head a c step _ ih =>
    by_cases haz : a = z
    · exact Or.inl haz
    · right
      rcases ih with e | ⟨mid, p⟩
      · subst e
        exact ⟨[], .single haz step⟩
      · by_cases hac : a = c
        · subst hac
          exact ⟨mid, p⟩
        · by_cases hmid : a ∈ mid
          · exact p.suffix hmid
          · exact ⟨c :: mid, .cons hac haz hmid step p⟩

end SPath

/-- A `Mec.Reach` walk whose steps satisfy `C` is a `C`-walk. -/
theorem reach_lift {R : Fin n → Fin n → Bool} {D : Finset (Fin n)} {C : Fin n → Fin n → Prop}
    (h : ∀ x y, R x y = true → y ∉ D → C x y) {v w : Fin n} (reach : Mec.Reach R D v w) :
    Relation.ReflTransGen C v w := by
  unfold Mec.Reach at reach
  induction reach with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (h _ _ step.1 step.2)

/-! ## CtfLean diagrams with the same marks -/

/-- Two diagrams with the same directed edges and the same spouse pairs. -/
structure SameMarks (g h : Diagram (Fin n)) : Prop where
  directed : ∀ i j, g.directed i j ↔ h.directed i j
  spouses : ∀ i j, Spouses g i j ↔ Spouses h i j

namespace SameMarks

variable {g h : Diagram (Fin n)}

theorem symm (s : SameMarks g h) : SameMarks h g :=
  ⟨fun i j => (s.directed i j).symm, fun i j => (s.spouses i j).symm⟩

theorem marked (s : SameMarks g h) (x : Fin n) (a : Bool) (y : Fin n) (b : Bool) :
    markedEdge g x a y b ↔ markedEdge h x a y b := by
  have sp := s.spouses x y
  unfold Spouses at sp
  unfold markedEdge
  rw [s.directed x y, s.directed y x, sp]

theorem anc (s : SameMarks g h) {x y : Fin n} (p : Ancestor g.directed x y) :
    Ancestor h.directed x y := by
  induction p with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih ((s.directed _ _).mp e)

theorem adj (s : SameMarks g h) (x y : Fin n) : GraphAdj g x y ↔ GraphAdj h x y := by
  unfold GraphAdj
  rw [s.directed x y, s.directed y x, s.spouses x y]

theorem head (s : SameMarks g h) (x y : Fin n) : HeadInto g x y ↔ HeadInto h x y := by
  unfold HeadInto
  rw [s.directed x y, s.spouses x y]

theorem collider (s : SameMarks g h) {ok ok' : Fin n → Prop} (hok : ∀ v, ok v → ok' v)
    {x y : Fin n} {a b : Bool} {l : List (Fin n)} (p : ColliderPath g ok x a y b l) :
    ColliderPath h ok' x a y b l := by
  induction p with
  | single hne e => exact .single hne ((s.marked _ _ _ _).mp e)
  | prepend h1 h2 h3 e hy _ ih =>
    exact .prepend h1 h2 h3 ((s.marked _ _ _ _).mp e) (hok _ hy) ih

theorem projected (s : SameMarks g h) {x y : Fin n} (p : projectedAdj g x y) :
    projectedAdj h x y := by
  obtain ⟨a, b, l, path⟩ := p
  exact ⟨a, b, l, s.collider (fun _ hv => hv.imp s.anc s.anc) path⟩

theorem walk (s : SameMarks g h) {ok ok' : Fin n → Bool → Bool → Prop}
    (hok : ∀ v i o, ok v i o → ok' v i o) {x y : Fin n} {a b : Bool} {l : List (Fin n)}
    (p : MixedWalk g ok x a y b l) : MixedWalk h ok' x a y b l := by
  induction p with
  | edge e => exact .edge ((s.marked _ _ _ _).mp e)
  | prepend e al _ ih => exact .prepend ((s.marked _ _ _ _).mp e) (hok _ _ _ al) ih

theorem active (s : SameMarks g h) {cond : Fin n → Prop} {v : Fin n} {i o : Bool}
    (hA : ActiveAt g cond v i o) : ActiveAt h cond v i o := by
  refine ⟨fun both => ?_, hA.2⟩
  obtain ⟨c, hc, anc⟩ := hA.1 both
  exact ⟨c, hc, s.anc anc⟩

theorem connected (s : SameMarks g h) {cond : Fin n → Prop} {x y : Fin n}
    (c : MConnected g cond x y) : MConnected h cond x y := by
  obtain ⟨a, b, l, w, nd⟩ := c
  exact ⟨a, b, l, s.walk (fun _ _ _ hA => s.active hA) w, nd⟩

theorem equivalent (s : SameMarks g h) {k : Diagram (Fin n)} (e : MarkovEquivalent g k) :
    MarkovEquivalent h k := fun x y cond hne hx hy =>
  ⟨fun c => (e x y cond hne hx hy).mp (s.symm.connected c),
    fun c => s.connected ((e x y cond hne hx hy).mpr c)⟩

theorem base (s : SameMarks g h) (bg : BaseMAG g) : BaseMAG h where
  acyclic x y e back := bg.acyclic x y ((s.directed x y).mpr e) (s.symm.anc back)
  ancestral x y sp :=
    ⟨fun a => (bg.ancestral x y ((s.spouses x y).mpr sp)).1 (s.symm.anc a),
      fun a => (bg.ancestral x y ((s.spouses x y).mpr sp)).2 (s.symm.anc a)⟩
  maximal x y p := (s.adj x y).mp (bg.maximal x y (s.symm.projected p))

end SameMarks

/-! ## CtfLean candidates as Mec MAGs -/

/-- A CtfLean diagram as a Mec ADMG; the bidirected edges are stored in both orders. -/
noncomputable def ofDiagram (g : Diagram (Fin n)) : ADMG n := by
  classical
  exact ⟨fun i j => decide (g.directed i j), fun i j => decide (Spouses g i j)⟩

theorem ofDiagram_dir (g : Diagram (Fin n)) (i j : Fin n) :
    (ofDiagram g).dir i j = true ↔ g.directed i j := by
  unfold ofDiagram
  simp

theorem ofDiagram_bi (g : Diagram (Fin n)) (i j : Fin n) :
    (ofDiagram g).bi i j = true ↔ Spouses g i j := by
  unfold ofDiagram
  simp

theorem spouses_symm {g : Diagram (Fin n)} {i j : Fin n} (h : Spouses g i j) : Spouses g j i :=
  Or.symm h

theorem sameMarks_ofDiagram (g : Diagram (Fin n)) : SameMarks (diagram (ofDiagram g)) g where
  directed i j := ofDiagram_dir g i j
  spouses i j := by
    show ((ofDiagram g).bi i j = true ∨ (ofDiagram g).bi j i = true) ↔ Spouses g i j
    rw [ofDiagram_bi, ofDiagram_bi]
    exact ⟨fun h => h.elim id spouses_symm, Or.inl⟩

theorem ofDiagram_wf {g : Diagram (Fin n)} (bg : BaseMAG g) : (ofDiagram g).WF := by
  refine ⟨fun i => ?_, fun i => ?_, fun i j => ?_, fun i j e back => ?_⟩
  · exact Bool.eq_false_iff.mpr fun h => bg.acyclic i i ((ofDiagram_dir g i i).mp h) (.refl i)
  · exact Bool.eq_false_iff.mpr fun h =>
      (bg.ancestral i i ((ofDiagram_bi g i i).mp h)).1 (.refl i)
  · exact Bool.eq_iff_iff.mpr
      ⟨fun h => (ofDiagram_bi g j i).mpr (spouses_symm ((ofDiagram_bi g i j).mp h)),
        fun h => (ofDiagram_bi g i j).mpr (spouses_symm ((ofDiagram_bi g j i).mp h))⟩
  · exact bg.acyclic i j ((ofDiagram_dir g i j).mp e)
      ((sameMarks_ofDiagram g).anc (anc_iff.mp back))

/-- Every CtfLean candidate of the class is a Mec MAG of the class. -/
theorem mec_ofDiagram {M0 : ADMG n} (h0 : M0.IsMAG) {g : Diagram (Fin n)} (bg : BaseMAG g)
    (equiv : MarkovEquivalent (diagram M0) g) : MEC M0 (ofDiagram g) :=
  (mec_iff h0.wf (ofDiagram_wf bg)).mpr
    ⟨(sameMarks_ofDiagram g).symm.base bg,
      (sameMarks_ofDiagram g).symm.equivalent
        (CtfLean.LEGMarkSelection.MarkovEquivalent.symm equiv)⟩

/-- Every Mec MAG of the class is a CtfLean candidate of the class. -/
theorem candidate_of_mec {M0 M : ADMG n} (h0 : M0.IsMAG) (hM : MEC M0 M) :
    BaseMAG (diagram M) ∧ MarkovEquivalent (diagram M0) (diagram M) := by
  obtain ⟨b, e⟩ := (mec_iff h0.wf hM.1.wf).mp hM
  exact ⟨b, CtfLean.LEGMarkSelection.MarkovEquivalent.symm e⟩

/-! ## PAG marks are the invariant marks -/

theorem markAt_arrow_iff (G : ADMG n) (i j : Fin n) :
    G.markAt i j = some .arrow ↔ (G.dir i j = true ∨ G.bi i j = true) := by
  unfold ADMG.markAt
  cases h1 : G.dir i j <;> cases h2 : G.bi i j <;> cases h3 : G.dir j i <;> simp

theorem markAt_tail_iff (G : ADMG n) (i j : Fin n) :
    G.markAt j i = some .tail ↔ (G.dir j i = false ∧ G.bi j i = false ∧ G.dir i j = true) := by
  unfold ADMG.markAt
  cases h1 : G.dir j i <;> cases h2 : G.bi j i <;> cases h3 : G.dir i j <;> simp

variable {P : PMG n} {M0 : ADMG n}

/-- An arrowhead of the PAG is an invariant arrowhead. -/
theorem pag_arrow_iff (hP : IsPAG P M0) (i j : Fin n) :
    P.m i j = some .arrow ↔ InvariantHead (diagram M0) i j := by
  classical
  constructor
  · intro h c bc ec
    have hM := mec_ofDiagram hP.1 bc ec
    have hmark := hP.mark hM h (by decide)
    rcases (markAt_arrow_iff _ i j).mp hmark with d | b
    · exact .inl ((ofDiagram_dir c i j).mp d)
    · exact .inr ((ofDiagram_bi c i j).mp b)
  · intro h
    have all : ∀ M, MEC M0 M → M.markAt i j = some .arrow := by
      intro M hM
      obtain ⟨bM, eM⟩ := candidate_of_mec hP.1 hM
      rcases h (diagram M) bM eM with d | sp
      · exact (markAt_arrow_iff M i j).mpr (.inl d)
      · refine (markAt_arrow_iff M i j).mpr (.inr ?_)
        rcases sp with b | b
        · exact b
        · exact (hM.1.wf.bi_symm i j).trans b
    have adj : M0.adj i j = true := by
      rcases (markAt_arrow_iff M0 i j).mp (all M0 (MEC.refl hP.1)) with d | b
      · simp [ADMG.adj, d]
      · simp [ADMG.adj, b]
    have adj' : ¬ (M0.adj i j = false) := by simp [adj]
    rw [hP.2 i j]
    unfold pagMark
    rw [if_neg adj', if_pos all]

/-- A tail of the PAG at `i` on the edge with `j` is an invariant edge `i → j`. -/
theorem pag_tail_iff (hP : IsPAG P M0) (i j : Fin n) :
    P.m j i = some .tail ↔ InvariantTail (diagram M0) i j := by
  classical
  constructor
  · intro h c bc ec
    have hM := mec_ofDiagram hP.1 bc ec
    have hmark := hP.mark hM h (by decide)
    exact (ofDiagram_dir c i j).mp ((markAt_tail_iff _ i j).mp hmark).2.2
  · intro h
    have all : ∀ M, MEC M0 M → M.markAt j i = some .tail := by
      intro M hM
      obtain ⟨bM, eM⟩ := candidate_of_mec hP.1 hM
      exact (hM.1.markAt_of_dir (h (diagram M) bM eM)).2
    have adj : M0.adj j i = true := by
      have := (markAt_tail_iff M0 i j).mp (all M0 (MEC.refl hP.1))
      simp [ADMG.adj, this.2.2]
    have adj' : ¬ (M0.adj j i = false) := by simp [adj]
    have notArrow : ¬ ∀ M, MEC M0 M → M.markAt j i = some .arrow := by
      intro hall
      have := (hall M0 (MEC.refl hP.1)).symm.trans (all M0 (MEC.refl hP.1))
      simp at this
    rw [hP.2 j i]
    unfold pagMark
    rw [if_neg adj', if_neg notArrow, if_pos all]

/-- A definite directed edge of the PAG is an invariant directed edge. -/
theorem pag_dirEdge_iff (hP : IsPAG P M0) (i j : Fin n) :
    P.dirEdge i j = true ↔ InvariantTail (diagram M0) i j := by
  unfold PMG.dirEdge
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨t, _⟩
    exact (pag_tail_iff hP i j).mp t
  · intro h
    exact ⟨(pag_tail_iff hP i j).mpr h, (pag_arrow_iff hP i j).mpr fun c bc ec => .inl (h c bc ec)⟩

theorem biE_parts {i j : Fin n} (h : PMGVis.biE P i j = true) :
    P.m i j = some .arrow ∧ P.m j i = some .arrow := by
  simpa [PMGVis.biE] using h

/-- A bidirected edge of the PAG is an edge with two invariant arrowheads. -/
theorem pag_biE_iff (hP : IsPAG P M0) (i j : Fin n) :
    PMGVis.biE P i j = true ↔ InvariantHead (diagram M0) i j ∧ InvariantHead (diagram M0) j i := by
  rw [← pag_arrow_iff hP, ← pag_arrow_iff hP]
  constructor
  · exact biE_parts
  · intro h
    simp [PMGVis.biE, h.1, h.2]

theorem pag_adj_iff (hP : IsPAG P M0) (i j : Fin n) :
    P.adj i j = true ↔ GraphAdj (diagram M0) i j := by
  rw [hP.adj (MEC.refl hP.1) i j, graphAdj_iff hP.1.wf]

theorem pag_adj_symm (hP : IsPAG P M0) {i j : Fin n} (h : P.adj i j = true) :
    P.adj j i = true := by
  have e1 := hP.adj (MEC.refl hP.1) i j
  have e2 := hP.adj (MEC.refl hP.1) j i
  rw [e2, hP.1.wf.adj_comm, ← e1]
  exact h

theorem dirEdge_self_false (hP : IsPAG P M0) (b : Fin n) : P.dirEdge b b ≠ true := by
  simp [PMG.dirEdge, hP.m_self b]

/-! ## Visibility -/

/-- The steps of a visibility witness for `a → b` that starts at `c`. -/
def VisStep (P : PMG n) (a b c x y : Fin n) : Prop :=
  (x = c ∧ P.m x y = some .arrow ∧ (y = a ∨ P.dirEdge y b = true)) ∨
    (PMGVis.biE P x y = true ∧ (y = a ∨ P.dirEdge y b = true))

theorem VisStep.arrow {a b c x y : Fin n} (h : VisStep P a b c x y) : P.m x y = some .arrow := by
  rcases h with ⟨_, h, _⟩ | ⟨h, _⟩
  · exact h
  · exact (biE_parts h).1

theorem VisStep.target {a b c x y : Fin n} (h : VisStep P a b c x y) :
    y = a ∨ P.dirEdge y b = true := by
  rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> exact h

theorem VisStep.biE {a b c x y : Fin n} (h : VisStep P a b c x y) (hx : x ≠ c) :
    PMGVis.biE P x y = true := by
  rcases h with ⟨e, _⟩ | ⟨h, _⟩
  · exact absurd e hx
  · exact h

/-- The collider prefix of an invariant visibility witness is a witness walk in the PAG. -/
theorem prefix_walk (hP : IsPAG P M0) {b : Fin n} :
    ∀ {x : Fin n} {inside : List (Fin n)} {z : Fin n},
      InvariantParentColliderPrefix (diagram M0) b x inside z →
      (inside = [] ∧ P.m x z = some .arrow) ∨
        ∃ y rest, inside = y :: rest ∧ P.m x y = some .arrow ∧ P.dirEdge y b = true ∧
          ∃ w, Mec.Reach (PMGVis.biE P)
              (Finset.univ.filter fun t => P.dirEdge t b = false) y w ∧
            PMGVis.biE P w z = true := by
  intro x inside z p
  induction p with
  | edge hd => exact Or.inl ⟨rfl, (pag_arrow_iff hP _ _).mpr hd⟩
  | prepend hd ht hback _ ih =>
    refine Or.inr ⟨_, _, rfl, (pag_arrow_iff hP _ _).mpr hd, (pag_dirEdge_iff hP _ _).mpr ht, ?_⟩
    rcases ih with ⟨e, hyz⟩ | ⟨y'', rest', e, hyy, hyb, w, reach, hw⟩
    · subst e
      exact ⟨_, Mec.Reach.refl _,
        (pag_biE_iff hP _ _).mpr ⟨(pag_arrow_iff hP _ _).mp hyz, hback⟩⟩
    · subst e
      refine ⟨w, Mec.Reach.head ((pag_biE_iff hP _ _).mpr
        ⟨(pag_arrow_iff hP _ _).mp hyy, hback⟩) ?_ reach, hw⟩
      simp [hyb]

/-- Invariant visibility gives graphical visibility in the PAG. -/
theorem visible_of_invariant (hP : IsPAG P M0) {a b : Fin n}
    (h : InvariantVisibility (diagram M0) a b) : PMGVis.Visible P a b := by
  obtain ⟨tail, d, internal, nd, nonadj, pre⟩ := h
  refine ⟨(pag_dirEdge_iff hP a b).mpr tail, d, ?_, ?_, ?_⟩
  · intro e
    subst e
    exact (List.nodup_cons.mp nd).1 (List.mem_append_right _ (by simp))
  · exact Bool.eq_false_iff.mpr fun hadj => nonadj ((pag_adj_iff hP d b).mp hadj)
  · rcases prefix_walk hP pre with ⟨_, h⟩ | ⟨y, _, _, hy, hyb, w, reach, hw⟩
    · exact Or.inl h
    · exact Or.inr ⟨y, w, hy, hyb, reach, hw⟩

/-- Graphical visibility in the PAG gives invariant visibility: the witness walk is shortened to
a collider path. -/
theorem invariant_of_visible (hP : IsPAG P M0) {a b : Fin n} (h : PMGVis.Visible P a b) :
    InvariantVisibility (diagram M0) a b := by
  obtain ⟨hab, c, hcb, hcadj, hwit⟩ := h
  have tail := (pag_dirEdge_iff hP a b).mp hab
  have aParts : P.m b a = some .tail ∧ P.m a b = some .arrow := by
    simpa [PMG.dirEdge] using hab
  have aAdj : P.adj a b = true := by simp [PMG.adj, aParts.2]
  have hac : c ≠ a := by
    intro e
    rw [e, aAdj] at hcadj
    exact Bool.noConfusion hcadj
  have hba : b ≠ a := fun e => by subst e; exact dirEdge_self_false hP _ hab
  have nonadj : ¬ GraphAdj (diagram M0) c b := fun g => by
    rw [(pag_adj_iff hP c b).mpr g] at hcadj
    exact Bool.noConfusion hcadj
  have walk : Relation.ReflTransGen (VisStep P a b c) c a := by
    rcases hwit with direct | ⟨v, w, hcv, hvb, reach, hwa⟩
    · exact Relation.ReflTransGen.single (Or.inl ⟨rfl, direct, Or.inl rfl⟩)
    · have mid : Relation.ReflTransGen (VisStep P a b c) v w := by
        exact reach_lift (fun _ _ hxy hy => Or.inr ⟨hxy, Or.inr (by simpa using hy)⟩) reach
      exact Relation.ReflTransGen.head (Or.inl ⟨rfl, hcv, Or.inr hvb⟩)
        (mid.tail (Or.inr ⟨hwa, Or.inl rfl⟩))
  obtain ⟨mid, p⟩ := (SPath.exists_of_reflTransGen walk).resolve_left hac
  have build : ∀ {x z : Fin n} {l : List (Fin n)}, SPath (VisStep P a b c) x z l → z = a →
      c ∉ l → InvariantParentColliderPrefix (diagram M0) b x l z := by
    intro x z l q
    induction q with
    | single _ step => intro _ _; exact .edge ((pag_arrow_iff hP _ _).mp step.arrow)
    | @cons x' y' z' l' _ _ _ step rest ih =>
      intro hz hc
      have hyc : y' ≠ c := fun e => hc (List.mem_cons.mpr (Or.inl e.symm))
      have hcl : c ∉ l' := fun m => hc (List.mem_cons_of_mem _ m)
      have hya : y' ≠ a := fun e => rest.ne_last (e.trans hz.symm)
      have hyb : P.dirEdge y' b = true := step.target.resolve_left hya
      have back : P.m (l'.headD z') y' = some .arrow := (biE_parts (rest.firstStep.biE hyc)).2
      exact .prepend ((pag_arrow_iff hP _ _).mp step.arrow) ((pag_dirEdge_iff hP _ _).mp hyb)
        ((pag_arrow_iff hP _ _).mp back) (ih hz hcl)
  have hcmid : c ∉ mid := by
    intro m
    have := p.nodup
    exact (List.nodup_cons.mp this).1 (List.mem_append_left _ m)
  have hbmid : b ∉ c :: (mid ++ [a]) := by
    intro hm
    rcases List.mem_cons.mp hm with e | hm
    · exact hcb e.symm
    · rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨w, hw⟩ := p.target_mem b hm
        exact dirEdge_self_false hP b (hw.target.resolve_left hba)
      · exact hba (List.mem_singleton.mp hm)
  have nd : (c :: (mid ++ [a, b])).Nodup := by
    have e : c :: (mid ++ [a, b]) = (c :: (mid ++ [a])) ++ [b] := by simp
    rw [e]
    exact nodup_snoc p.nodup hbmid
  exact ⟨tail, c, mid, nd, nonadj, build p rfl hcmid⟩

theorem pag_visible_iff (hP : IsPAG P M0) (a b : Fin n) :
    PMGVis.Visible P a b ↔ InvariantVisibility (diagram M0) a b :=
  ⟨invariant_of_visible hP, visible_of_invariant hP⟩

theorem pag_invisEdge_iff (hP : IsPAG P M0) (a b : Fin n) :
    PMGVis.InvisEdge P a b ↔ GraphAdj (diagram M0) a b ∧
      ¬ InvariantVisibility (diagram M0) a b ∧ ¬ InvariantVisibility (diagram M0) b a := by
  unfold PMGVis.InvisEdge
  rw [pag_adj_iff hP, pag_visible_iff hP, pag_visible_iff hP]

theorem invisEdge_symm (hP : IsPAG P M0) {x y : Fin n} (h : PMGVis.InvisEdge P x y) :
    PMGVis.InvisEdge P y x :=
  ⟨pag_adj_symm hP h.1, h.2.2, h.2.1⟩

/-- A bidirected edge is never a visible directed edge. -/
theorem invisEdge_of_biE (_hP : IsPAG P M0) {x y : Fin n} (h : PMGVis.biE P x y = true) :
    PMGVis.InvisEdge P x y := by
  have hm := biE_parts h
  refine ⟨by simp [PMG.adj, hm.1], fun v => ?_, fun v => ?_⟩
  · have := v.1
    simp [PMG.dirEdge, hm.2] at this
  · have := v.1
    simp [PMG.dirEdge, hm.1] at this

/-! ## pc paths -/

theorem invis_of_incidence (hP : IsPAG P M0) {x y : Fin n} {a b : Bool}
    (inc : PcIncidence (diagram M0) x a y b) : PMGVis.InvisEdge P x y :=
  (pag_invisEdge_iff hP x y).mpr ⟨inc.1, inc.2.1, inc.2.2.1⟩

theorem incidence_of_invis (hP : IsPAG P M0) {x y : Fin n} {a b : Bool}
    (inv : PMGVis.InvisEdge P x y) (ha : a = true → P.m y x = some .arrow)
    (hb : b = true → P.m x y = some .arrow) : PcIncidence (diagram M0) x a y b := by
  obtain ⟨g, v1, v2⟩ := (pag_invisEdge_iff hP x y).mp inv
  exact ⟨g, v1, v2, fun h => (pag_arrow_iff hP _ _).mp (ha h),
    fun h => (pag_arrow_iff hP _ _).mp (hb h)⟩

/-- The tail of a pc path after its first interior vertex is a walk through bidirected edges
inside the set, followed by an invisible edge with an arrowhead at its near end. -/
theorem pcPath_walk (hP : IsPAG P M0) {H : Finset (Fin n)} :
    ∀ {x : Fin n} {a : Bool} {t : Fin n} {b : Bool} {l : List (Fin n)},
      PcPath (diagram M0) (· ∈ H) x a t b l → a = true →
      ∃ v₂, Mec.Reach (PMGVis.biE P) (Finset.univ \ H) x v₂ ∧ PMGVis.InvisEdge P t v₂ ∧
        P.m t v₂ = some .arrow := by
  intro x a t b l path
  induction path with
  | single _ inc =>
    intro ha
    exact ⟨_, Mec.Reach.refl _, invisEdge_symm hP (invis_of_incidence hP inc),
      (pag_arrow_iff hP _ _).mpr (inc.2.2.2.1 ha)⟩
  | prepend _ _ _ inc hx _ ih =>
    intro ha
    obtain ⟨v₂, reach, hinv, harrow⟩ := ih rfl
    refine ⟨v₂, Mec.Reach.head ((pag_biE_iff hP _ _).mpr
      ⟨inc.2.2.2.2 rfl, inc.2.2.2.1 ha⟩) ?_ reach, hinv, harrow⟩
    simpa using hx

/-- A pc path of the CtfLean model gives the pc relation of the shared PMG layer. -/
theorem pcRel_of_pcRelated (hP : IsPAG P M0) {H : Finset (Fin n)} {s t : Fin n}
    (h : PcRelated (diagram M0) (· ∈ H) s t) : PMGVis.PCRel P H s t := by
  obtain ⟨hs, ht, rest⟩ := h
  refine ⟨hs, ht, ?_⟩
  rcases rest with e | ⟨middle, path⟩
  · exact Or.inl e
  · cases path with
    | single _ inc => exact Or.inr (Or.inl (invis_of_incidence hP inc))
    | prepend _ _ _ inc hx rest =>
      obtain ⟨v₂, reach, hinv, harrow⟩ := pcPath_walk hP rest rfl
      exact Or.inr (Or.inr ⟨_, v₂, hx, invis_of_incidence hP inc,
        (pag_arrow_iff hP _ _).mpr (inc.2.2.2.2 rfl), reach, hinv, harrow⟩)

/-- The steps of a pc walk from `s` to `t` inside `H`. -/
def PcStep (P : PMG n) (H : Finset (Fin n)) (s t x y : Fin n) : Prop :=
  (x = s ∧ PMGVis.InvisEdge P x y ∧ P.m x y = some .arrow ∧ y ∈ H) ∨
    (PMGVis.biE P x y = true ∧ y ∈ H) ∨
    (y = t ∧ PMGVis.InvisEdge P x y ∧ P.m y x = some .arrow)

theorem PcStep.invis (hP : IsPAG P M0) {H : Finset (Fin n)} {s t x y : Fin n}
    (h : PcStep P H s t x y) : PMGVis.InvisEdge P x y := by
  rcases h with ⟨_, h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩
  · exact h
  · exact invisEdge_of_biE hP h
  · exact h

/-- The pc relation of the shared PMG layer gives a pc path of the CtfLean model: the walk is
shortened to a path. -/
theorem pcRelated_of_pcRel (hP : IsPAG P M0) {H : Finset (Fin n)} {s t : Fin n}
    (h : PMGVis.PCRel P H s t) : PcRelated (diagram M0) (· ∈ H) s t := by
  obtain ⟨hs, ht, rest⟩ := h
  refine ⟨hs, ht, ?_⟩
  by_cases hst : s = t
  · exact Or.inl hst
  right
  rcases rest with e | inv | ⟨v₁, v₂, hv₁, inv₁, ar₁, reach, inv₂, ar₂⟩
  · exact absurd e hst
  · exact ⟨[], .single hst (incidence_of_invis hP inv (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)))⟩
  have walk : Relation.ReflTransGen (PcStep P H s t) s t := by
    have mid : Relation.ReflTransGen (PcStep P H s t) v₁ v₂ := by
      exact reach_lift (fun _ _ hxy hy => Or.inr (Or.inl ⟨hxy, by simpa using hy⟩)) reach
    exact Relation.ReflTransGen.head (Or.inl ⟨rfl, inv₁, ar₁, hv₁⟩)
      (mid.tail (Or.inr (Or.inr ⟨rfl, invisEdge_symm hP inv₂, ar₂⟩)))
  obtain ⟨mid, p⟩ := (SPath.exists_of_reflTransGen walk).resolve_left hst
  have inner : ∀ {x z : Fin n} {l : List (Fin n)}, SPath (PcStep P H s t) x z l → z = t →
      x ≠ s → s ∉ l → PcPath (diagram M0) (· ∈ H) x true z false l := by
    intro x z l q
    induction q with
    | single hne step =>
      intro hz hxs _
      refine .single hne (incidence_of_invis hP (step.invis hP) (fun _ => ?_)
        (fun h => absurd h (by decide)))
      rcases step with ⟨e, _⟩ | ⟨hb, _⟩ | ⟨_, _, ar⟩
      · exact absurd e hxs
      · exact (biE_parts hb).2
      · exact ar
    | @cons x' y' z' l' hxy hxz hxl step rest ih =>
      intro hz hxs hsl
      have hys : y' ≠ s := fun e => hsl (List.mem_cons.mpr (Or.inl e.symm))
      have hsl' : s ∉ l' := fun m => hsl (List.mem_cons_of_mem _ m)
      have hyz : y' ≠ z' := rest.ne_last
      have hyH : y' ∈ H ∧ PMGVis.biE P x' y' = true := by
        rcases step with ⟨e, _⟩ | ⟨hb, hy⟩ | ⟨e, _⟩
        · exact absurd e hxs
        · exact ⟨hy, hb⟩
        · exact absurd (e.trans hz.symm) hyz
      exact .prepend hxy hxz hxl
        (incidence_of_invis hP (invisEdge_of_biE hP hyH.2) (fun _ => (biE_parts hyH.2).2)
          (fun _ => (biE_parts hyH.2).1)) hyH.1 (ih hz hys hsl')
  rcases p.decompose with ⟨e, _, step⟩ | ⟨y, l, e, hxy, hxz, hxl, step, rest⟩
  · subst e
    exact ⟨[], .single hst (incidence_of_invis hP (step.invis hP) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)))⟩
  · subst e
    have hyt : y ≠ t := rest.ne_last
    have hyH : y ∈ H ∧ P.m s y = some .arrow := by
      rcases step with ⟨_, _, ar, hy⟩ | ⟨hb, hy⟩ | ⟨e, _⟩
      · exact ⟨hy, ar⟩
      · exact ⟨hy, (biE_parts hb).1⟩
      · exact absurd e hyt
    have hys : y ≠ s := fun e => hxy e.symm
    exact ⟨y :: l, .prepend hxy hxz hxl (incidence_of_invis hP (step.invis hP)
      (fun h => absurd h (by decide)) (fun _ => hyH.2)) hyH.1 (inner rest rfl hys hxl)⟩

/-- The pc relation of the shared PMG layer is the pc relation of the shared CTF layer. -/
theorem pcRel_iff_pcRelated (hP : IsPAG P M0) (H : Finset (Fin n)) (s t : Fin n) :
    PMGVis.PCRel P H s t ↔ PcRelated (diagram M0) (· ∈ H) s t :=
  ⟨pcRelated_of_pcRel hP, pcRel_of_pcRelated hP⟩

/-! ## Proposition 1 of Jaber, Zhang and Bareinboim (2019) on the `Mec` model -/

/-- **Jaber, Zhang and Bareinboim (2019), Proposition 1.**  In every SCM compatible with the PAG,
a vertex joined to `t ∈ T` by a bidirected path of the causal diagram inside `T` is pc-related
to `t` inside `T` (visibility evaluated in the PAG). -/
theorem cc_subset_pc (hP : IsPAG P M0) {X : Fin n → Type} {L : Type} {U : L → Type}
    [DecidableEq L] (M : Mech n X L U) (hc : M.CompatPAG M0) (T : Finset (Fin n)) {t w : Fin n}
    (ht : t ∈ T) (h : Mec.Reach M.diag.bi (Finset.univ \ T) t w) : PMGVis.PCRel P T t w := by
  have valid : BaseMAG (diagram M0) := (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  have finite : CtfLean.FiniteExogenous.Enumerated (Fin n) := ⟨List.finRange n, fun a => by simp⟩
  have districts :=
    CtfLean.PAGSemanticCircleBuckets.finite_actual_class_districts_in_original_pc valid finite
  have hmag : BaseMAG (diagram M.mag) := (isMAG_iff_baseMAG hc.1.wf).mp hc.1
  have hequiv : MarkovEquivalent (diagram M0) (diagram M.mag) := (candidate_of_mec hP.1 hc).2
  have hcompat : CompatibleWith (diagram M.mag) (diagram M.diag) := compatibleWith_mag M.diag_wf
  have walk : w ∈ T ∧ Ancestor (WithinSpouse (diagram M.diag) (· ∈ T)) t w := by
    unfold Mec.Reach at h
    induction h with
    | refl => exact ⟨ht, .refl t⟩
    | @tail x y _ step ih =>
      obtain ⟨hb, hyT⟩ := step
      have hy : y ∈ T := by simpa using hyT
      exact ⟨hy, .tail ih.2 ⟨ih.1, hy, .inl hb⟩⟩
  exact pcRel_of_pcRelated hP
    (districts (diagram M.diag) (diagram M.mag) hmag hequiv hcompat (· ∈ T) t w ht walk.1 walk.2)

end LabLean.Bridge.MecCtf
