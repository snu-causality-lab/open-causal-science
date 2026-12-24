import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Bridge.MecCtf.Pag

set_option linter.unusedSectionVars false

/-!
# MAGs of a partial mixed graph and the arrow completion (Wang, Qin and Zhou 2023)

Wang, Qin and Zhou (2023), *Sound and complete causal identification with latent variables
given local background knowledge*, Artificial Intelligence 322, 103964.  A partial mixed graph
(PMG) `Q` obtained from a PAG by valid local transformations and orientation closure represents
the MAGs `[Q]` of the class that agree with every non-circle mark of `Q`.  Their Lemma 16.1 says
that replacing every edge `x o→ y` by `x → y` and orienting each circle component without
unshielded colliders gives a MAG of `[Q]`.

This file states the part of that lemma used by the counterfactual paper as a property of `Q`
(`CompletesArrows`) and proves what follows from it, on the `Mec` model of the public base:

* `Agrees Q M`: `M` has the skeleton and every non-circle mark of `Q` (`M ∈ [Q]`).
* `possDir_of_dir`: an edge `x → y` of a MAG of `[Q]` is possibly directed in `Q`.
* `dir_iff_possDir`, `exists_parents_eq` (core of the paper's Lemma 3): in a MAG of `[Q]` that
  turns every `x o→ y` into `x → y`, a vertex without circle marks has exactly its possible
  parents of `Q` as parents.
* `pag_completes_arrows`: **the case of a PAG** (no local transformation).  The completion is
  the CTF layer's standard completion (Zhang 2008; Jaber et al. 2022, Lemma 6), read on the
  `Mec` model through `LabLean.Bridge.MecCtf`.
* `toPMG_completes_arrows`: a MAG of the class, read as a PMG without circles.

Lemma 16.1 and Theorems 1–3 of Wang, Qin and Zhou for PMGs after local transformations are not
formalized here (the public `Papers/WangQinZhou2023` covers Theorem 1 in part, not Theorem 3 or
Lemma 16.1).
-/

namespace LabLean.Pmg

open Mec

variable {n : ℕ}

/-- `M ∈ [Q]`: `M` has the skeleton of `Q` and every non-circle mark of `Q`. -/
def Agrees (Q : PMG n) (M : ADMG n) : Prop :=
  (∀ x y, Q.adj x y = M.adj x y) ∧
    ∀ x y (k : Mark), Q.m x y = some k → k ≠ .circle → M.markAt x y = some k

/-- The conclusion of Lemma 16.1 of Wang, Qin and Zhou (2023) that the counterfactual paper
uses: some MAG of the class of `M0` in `[Q]` turns every edge `x o→ y` of `Q` into `x → y`. -/
def CompletesArrows (Q : PMG n) (M0 : ADMG n) : Prop :=
  ∃ M, MEC M0 M ∧ Agrees Q M ∧
    ∀ x y, Q.m x y = some .arrow → Q.m y x = some .circle → M.dir x y = true

/-- An edge `x → y` of a MAG of `[Q]` is possibly directed in `Q`. -/
theorem possDir_of_dir {Q : PMG n} {M : ADMG n} (hM : M.IsMAG) (agree : Agrees Q M)
    {x y : Fin n} (h : M.dir x y = true) : Q.possDir x y = true := by
  obtain ⟨hxy, hyx⟩ := hM.markAt_of_dir h
  unfold PMG.possDir
  rw [decide_eq_true_iff]
  refine ⟨?_, fun e => ?_, fun e => ?_⟩
  · show Q.adj x y = true
    rw [agree.1 x y]
    simp [ADMG.adj, h]
  · have := agree.2 y x _ e (by decide)
    rw [hyx] at this
    exact absurd this (by decide)
  · have := agree.2 x y _ e (by decide)
    rw [hxy] at this
    exact absurd this (by decide)

/-- In a MAG of `[Q]` that turns every `x o→ y` into `x → y`, the parents of a vertex without
circle marks are its possible parents in `Q`. -/
theorem dir_iff_possDir {Q : PMG n} {M : ADMG n} (hM : M.IsMAG) (agree : Agrees Q M)
    (arrows : ∀ x y, Q.m x y = some .arrow → Q.m y x = some .circle → M.dir x y = true)
    {w : Fin n} (noCircle : ∀ x, Q.m x w ≠ some .circle) (x : Fin n) :
    M.dir x w = true ↔ Q.possDir x w = true := by
  refine ⟨possDir_of_dir hM agree, fun h => ?_⟩
  unfold PMG.possDir at h
  rw [decide_eq_true_iff] at h
  obtain ⟨hadj, hnotArrow, hnotTail⟩ := h
  have hxw : Q.m x w = some .arrow := by
    obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hadj
    cases k with
    | tail => exact absurd hk hnotTail
    | arrow => exact hk
    | circle => exact absurd hk (noCircle x)
  have hadj' : (Q.m w x).isSome = true := by
    show Q.adj w x = true
    rw [agree.1 w x, hM.wf.adj_comm, ← agree.1 x w]
    exact hadj
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hadj'
  cases k with
  | arrow => exact absurd hk hnotArrow
  | circle => exact arrows x w hxw hk
  | tail =>
    have := agree.2 w x _ hk (by decide)
    exact ((LabLean.Bridge.MecCtf.markAt_tail_iff M x w).mp this).2.2

/-- **Core of Lemma 3 of the counterfactual paper.**  If some MAG of the class completes the
arrows of `Q`, one MAG of `[Q]` has, at every vertex without circle marks in `Q`, exactly the
possible parents of `Q` as parents. -/
theorem exists_parents_eq {Q : PMG n} {M0 : ADMG n} (h : CompletesArrows Q M0) :
    ∃ M, MEC M0 M ∧ Agrees Q M ∧ ∀ w, (∀ x, Q.m x w ≠ some .circle) →
      ∀ x, M.dir x w = true ↔ Q.possDir x w = true := by
  obtain ⟨M, hM, agree, arrows⟩ := h
  exact ⟨M, hM, agree, fun w noCircle x => dir_iff_possDir hM.1 agree arrows noCircle x⟩

/-! ## The PAG case -/

/-- Every MAG of the class of a PAG agrees with the PAG. -/
theorem agrees_of_mec {P : PMG n} {M0 M : ADMG n} (hP : IsPAG P M0) (hM : MEC M0 M) :
    Agrees P M :=
  ⟨fun x y => hP.adj hM x y, fun _ _ _ h hk => hP.mark hM h hk⟩

open CtfLean.BowDownward CtfLean.LatentProjection CtfLean.MaximalProjectionCompletion
  CtfLean.MSeparation CtfLean.LEGMarkSelection CtfLean.LoyalMAGCompletion
  CtfLean.CircleComponentOrientation CtfLean.FiniteExogenous in
/-- The standard completion of the CTF layer: every arrowhead that is invariant at one end only
becomes a directed edge, and the circle components are oriented without unshielded colliders.
The proof combines the shared lemmas exactly as the private
`PAGSemanticCircleBuckets.valid_standard_orientation_exists`. -/
theorem exists_standard_completion {V : Type} {reference : Diagram V} (valid : BaseMAG reference)
    (finite : Enumerated V) :
    ∃ circles : Diagram V, BaseMAG (completeWith reference circles) ∧
      MarkovEquivalent reference (completeWith reference circles) := by
  have balance := CtfLean.P1FromOrientationSupport.invariant_head_balance_of_orientation_support
    valid finite
    (CtfLean.OrientationRuleSaturation.exhausted_arrowhead_completeness_supplies_orientation_support
      valid finite (CtfLean.SaturatedArrowheadCompleteness.finite_MAG_exhausted_arrowhead_complete
        valid finite))
  have acyclic : Acyclic (circleSubdiagram reference) := by
    intro p x arrow backward
    exact valid.acyclic p x arrow.1
      (ancestor_mono (r := (circleSubdiagram reference).directed) (fun {_ _} e => e.1) backward)
  have ancestral (p x : V) (spouses : Spouses (circleSubdiagram reference) p x) :
      ¬ Ancestor (circleSubdiagram reference).directed p x ∧
      ¬ Ancestor (circleSubdiagram reference).directed x p := by
    have old := valid.ancestral p x (spouses.imp And.left And.left)
    exact ⟨fun f => old.1 (ancestor_mono (r := (circleSubdiagram reference).directed)
        (fun {_ _} e => e.1) f),
      fun r => old.2 (ancestor_mono (r := (circleSubdiagram reference).directed)
        (fun {_ _} e => e.1) r)⟩
  obtain ⟨circles, oriented, pure, skeleton, _, noCollider⟩ :=
    collider_free_DAG_extension finite (circleSubdiagram reference) acyclic ancestral
      (CtfLean.InvariantMarkBalance.circle_collider_free_of_balance valid balance)
  exact ⟨circles, CtfLean.LEGSeedFromPAG.valid_circle_completion valid finite circles oriented
    pure skeleton noCollider⟩

open LabLean.Bridge.MecCtf in
/-- **Lemma 16.1 for a PAG** (no local transformation; Zhang 2008, Jaber et al. 2022, Lemma 6):
some MAG of the class turns every edge `x o→ y` of the PAG into `x → y`. -/
theorem pag_completes_arrows {P : PMG n} {M0 : ADMG n} (hP : IsPAG P M0) :
    CompletesArrows P M0 := by
  have valid : CtfLean.LatentProjection.BaseMAG (diagram M0) :=
    (isMAG_iff_baseMAG hP.1.wf).mp hP.1
  obtain ⟨circles, base, equiv⟩ := exists_standard_completion valid ⟨List.finRange n, fun a => by simp⟩
  have hM := mec_ofDiagram hP.1 base equiv
  refine ⟨_, hM, agrees_of_mec hP hM, fun x y hxy hyx => ?_⟩
  apply (ofDiagram_dir _ x y).mpr
  have hadj : P.adj x y = true := by simp [PMG.adj, hxy]
  refine ⟨(pag_adj_iff hP x y).mp hadj, Or.inl ⟨(pag_arrow_iff hP x y).mp hxy, fun h => ?_⟩⟩
  rw [← pag_arrow_iff hP y x, hyx] at h
  exact absurd h (by decide)

/-! ## A MAG as a PMG -/

theorem markAt_ne_circle (M : ADMG n) (x y : Fin n) : M.markAt x y ≠ some .circle := by
  unfold ADMG.markAt
  split_ifs <;> simp

theorem agrees_toPMG (M : ADMG n) : Agrees M.toPMG M :=
  ⟨fun x y => ADMG.markAt_isSome x y, fun _ _ _ h _ => h⟩

/-- A MAG of the class, read as a PMG without circle marks, completes its (absent) arrows. -/
theorem toPMG_completes_arrows {M0 M : ADMG n} (hM : MEC M0 M) : CompletesArrows M.toPMG M0 :=
  ⟨M, hM, agrees_toPMG M, fun x y _ h => absurd h (markAt_ne_circle M y x)⟩

end LabLean.Pmg
