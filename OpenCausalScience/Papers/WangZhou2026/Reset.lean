module
public import OpenCausalScience.Papers.WangZhou2026.TailOnly

/-! # Resetting a component without fixed incoming heads

Wang and Zhou (2026), https://arxiv.org/abs/2612.24476v1
Definition 3, Appendix A.1 and Appendix D, Lemmas 28–29.

`lemma29` supplies exactly the field `TailOnly.Inputs.lemma29`. Its PMG
hypotheses are the first implication of Balance and the tail half of
Complete. The two external graph results are stated below for arbitrary
graphs of the given size. They are the inducing path characterization
of maximality (Richardson and Spirtes 2002, as cited in A.1) and the
skeleton and minimal collider path characterization of MAG equivalence
(Zhao et al. 2005, Theorem 2.1, as used in Lemma 29). We derive the
required invariance of internal marks directly using Complete.
-/

namespace OpenCausalScience.Papers.WangZhou2026.Reset

open TailOnly
open WangQinZhou2023.LocalBackgroundKnowledge (PMG)
open WangQinZhou2023.LocalTransformation (Agreement)
open Zhang2008OrientationRules.Orientations (AncestralMarks Directed)
open MixedGraph (Reach)

@[expose] public section

variable {n : Nat} {P : PMG n} {R M : MarkedGraph n} {x u v w : Fin n}

open Classical in
noncomputable def bit (P : PMG n) (x u : Fin n) (b : Bool) : Bool :=
  if Component P x u then false else b

noncomputable def rho (P : PMG n) (x : Fin n) (M : MarkedGraph n) : MarkedGraph n where
  marks a b := (M.marks a b).map fun m => (bit P x a m.1, bit P x b m.2)
  loop_free a := by simp [M.loop_free]
  swap_marks a b := by
    rw [M.swap_marks a b]
    cases M.marks a b <;> rfl

theorem rho_marks (P : PMG n) (x : Fin n) (M : MarkedGraph n) (a b : Fin n) :
    (rho P x M).marks a b =
      (M.marks a b).map fun m => (bit P x a m.1, bit P x b m.2) := rfl

theorem skeleton (P : PMG n) (x : Fin n) (M : MarkedGraph n) (a b : Fin n) :
    (rho P x M).adjacent a b = M.adjacent a b := by
  unfold MarkedGraph.adjacent
  rw [rho_marks]
  cases M.marks a b <;> rfl

theorem inside (h : Component P x u) (M : MarkedGraph n) (v : Fin n) :
    (rho P x M).arrowheadAt u v = false := by
  unfold MarkedGraph.arrowheadAt
  rw [rho_marks]
  cases M.marks u v with
  | none => rfl
  | some m =>
    change bit P x u m.1 = false
    simp [bit, h]

theorem outside (h : ¬ Component P x u) (M : MarkedGraph n) (v : Fin n) :
    (rho P x M).arrowheadAt u v = M.arrowheadAt u v := by
  unfold MarkedGraph.arrowheadAt
  rw [rho_marks]
  cases M.marks u v with
  | none => rfl
  | some m =>
    change bit P x u m.1 = m.1
    simp [bit, h]

theorem reset (P : PMG n) (x : Fin n) (M : MarkedGraph n) :
    TailOnly.Reset P x M (rho P x M) :=
  ⟨fun _ b h => inside h M b, fun _ b h => outside h M b⟩

theorem survives (h : (rho P x M).arrowheadAt u v = true) :
    ¬ Component P x u ∧ M.arrowheadAt u v = true := by
  have out : ¬ Component P x u := fun mem => by cases (inside mem M v).symm.trans h
  exact ⟨out, (outside out M v).symm.trans h⟩

theorem unchanged (a : ¬ Component P x u) (b : ¬ Component P x v) (M : MarkedGraph n) :
    (rho P x M).marks u v = M.marks u v := by
  rw [rho_marks]
  cases M.marks u v with
  | none => rfl
  | some m =>
    change some (bit P x u m.1, bit P x v m.2) = some m
    simp [bit, a, b]

theorem free_of_mem (free : ¬ Incoming P x) (mem : Component P x u) :
    ¬ Incoming P u := by
  unfold Component at mem
  induction mem with
  | refl => exact free
  | extend _ step _ => exact step.2.2

theorem agreement (free : ¬ Incoming P x) (ag : Agreement P M) :
    Agreement P (rho P x M) := by
  constructor
  · intro a b
    rw [skeleton]
    exact ag.adjacent a b
  · intro a b t
    by_cases mem : Component P x a
    · exact inside mem M b
    · exact (outside mem M b).trans (ag.tail t)
  · intro a b h
    have out : ¬ Component P x a := fun mem => free_of_mem free mem ⟨b, h⟩
    exact (outside out M b).trans (ag.head h)

theorem marks_of_adjacent (e : M.adjacent u v = true) :
    M.marks u v = some (M.arrowheadAt u v, M.arrowheadAt v u) := by
  obtain ⟨⟨a, b⟩, eq⟩ := Option.isSome_iff_exists.mp e
  unfold MarkedGraph.arrowheadAt
  simp [M.swap_marks u v, eq, Prod.swap]

theorem internal_edge (a : Component P x u) (b : Component P x v)
    (e : M.adjacent u v = true) : (rho P x M).marks u v = some (false, false) := by
  rw [marks_of_adjacent ((skeleton P x M u v).trans e), inside a, inside b]

def TailWitnesses (R : MarkedGraph n) (P : PMG n) : Prop :=
  ∀ a b, Circle P a b → ∃ G, Consistent R P G ∧ G.arrowheadAt a b = false

/-- A tail at a vertex with a fixed head forces the opposite head.
The circle case is the relevant contradiction in Lemma 28. -/
theorem opposite (complete : TailWitnesses R P) (base : Consistent R P M) (inc : Incoming P v)
    (t : Tail P v u) : Head P u v := by
  have e : P.Adjacent v u := by
    unfold Tail at t
    simp [PMG.Adjacent, t]
  have adj : P.Adjacent u v := (P.same_adjacencies u v).trans e
  obtain ⟨w, h⟩ := inc
  have impossible : ∀ G, Consistent R P G → G.arrowheadAt u v = false → False := by
    intro G g tail
    have line := marks_of_adjacent ((g.agrees.adjacent v u).mp e)
    rw [g.agrees.tail t, tail] at line
    cases (g.mag.1.no_head_at_undirected line (w := w)).symm.trans (g.agrees.head h)
  rcases trichotomy adj with tail | head | circle
  · exact (impossible M base (base.agrees.tail tail)).elim
  · exact head
  · obtain ⟨G, g, tail⟩ := complete u v circle
    exact (impossible G g tail).elim

theorem boundary (bal : P.BalancedArrowheads) (complete : TailWitnesses R P)
    (base : Consistent R P M) (free : ¬ Incoming P x)
    (a : Component P x u) (b : ¬ Component P x v) (e : P.Adjacent u v) :
    Head P v u := by
  have no := free_of_mem free a
  have inc : Incoming P v := by
    apply Classical.byContradiction
    intro absent
    unfold Component at a b
    exact b (Reach.extend a ⟨no, e, absent⟩)
  have rev : P.Adjacent v u := (P.same_adjacencies v u).trans e
  rcases trichotomy rev with t | h | c
  · exact (no ⟨v, opposite complete base inc t⟩).elim
  · exact h
  · obtain ⟨z, hz⟩ := inc
    have zv : z ≠ v := by
      intro eq
      subst z
      unfold Head at hz
      simp [P.loop_free] at hz
    have vu : v ≠ u := by
      intro eq
      subst v
      exact b a
    have zu : z ≠ u := by
      intro eq
      subst z
      cases hz.symm.trans c
    exact (no ⟨z, bal zv vu zu hz c⟩).elim

theorem outward (bal : P.BalancedArrowheads) (complete : TailWitnesses R P)
    (base : Consistent R P M) (free : ¬ Incoming P x)
    (a : Component P x u) (b : ¬ Component P x v) (e : M.adjacent u v = true) :
    Directed (rho P x M) u v := by
  have h := boundary bal complete base free a b ((base.agrees.adjacent u v).mpr e)
  unfold Directed
  rw [marks_of_adjacent ((skeleton P x M u v).trans e), inside a, outside b, base.agrees.head h]

theorem directed_head (step : Directed M u v) : M.arrowheadAt v u = true := by
  unfold Directed at step
  simp [MarkedGraph.arrowheadAt, M.swap_marks u v, step, Prod.swap]

theorem lift_reach (out : ¬ Component P x u)
    (path : Reach (Directed (rho P x M)) u v) :
    ¬ Component P x v ∧ Reach (Directed M) u v := by
  induction path with
  | refl => exact ⟨out, .refl _⟩
  | extend _ step ih =>
    have dst := (survives (directed_head step)).1
    unfold Directed at step
    rw [unchanged ih.1 dst] at step
    exact ⟨dst, .extend ih.2 step⟩

theorem ancestral (bal : P.BalancedArrowheads) (complete : TailWitnesses R P)
    (base : Consistent R P M) (free : ¬ Incoming P x) : AncestralMarks (rho P x M) := by
  constructor
  · intro a b c line
    by_cases ha : Component P x a
    · exact inside ha M c
    rw [outside ha]
    by_cases hb : Component P x b
    · have rev := (rho P x M).swap_marks a b
      rw [line] at rev
      have e : (rho P x M).adjacent b a = true := by simp [MarkedGraph.adjacent, rev]
      rw [skeleton] at e
      cases rev.symm.trans (outward bal complete base free hb ha e)
    · rw [unchanged ha hb] at line
      exact base.mag.1.no_head_at_undirected line
  · intro a b path head
    obtain ⟨out, old⟩ := survives head
    exact base.mag.1.no_head_into_ancestor (lift_reach out path).2 old

/-! Appendix A.1. Quantifying over list decompositions visits exactly
the consecutive pairs and triples. All uses have distinct endpoints. -/

def Triple (p : List (Fin n)) (a b c : Fin n) : Prop :=
  ∃ l r : List (Fin n), p = l ++ a :: b :: c :: r

structure Chain (G : MarkedGraph n) (s t : Fin n) (p : List (Fin n)) : Prop where
  distinct : s ≠ t
  first : p.head? = some s
  last : p.getLast? = some t
  simple : p.Nodup
  edges : ∀ (l r : List (Fin n)) a b, p = l ++ a :: b :: r → G.adjacent a b = true
  heads : ∀ a b c, Triple p a b c →
    G.arrowheadAt b a = true ∧ G.arrowheadAt b c = true

def Inducing (G : MarkedGraph n) (s t : Fin n) (p : List (Fin n)) : Prop :=
  Chain G s t p ∧ ∀ a b c, Triple p a b c →
    Reach (Directed G) b s ∨ Reach (Directed G) b t

def Minimal (G : MarkedGraph n) (s t : Fin n) (p : List (Fin n)) : Prop :=
  G.adjacent s t = false ∧ Chain G s t p ∧
    ∀ q, q.Sublist p → q.length < p.length → ¬ Chain G s t q

def MaximalityCriterion (n : Nat) : Prop :=
  ∀ G : MarkedGraph n, AncestralMarks G →
    (G.HasSeparators ↔ ∀ s t, G.adjacent s t = false → ∀ p, ¬ Inducing G s t p)

def EquivalenceCriterion (n : Nat) : Prop :=
  ∀ G H : MarkedGraph n, MAG G → MAG H →
    (G.SameSeparations H ↔ (∀ a b, G.adjacent a b = H.adjacent a b) ∧
      ∀ s t p, Minimal G s t p ↔ Minimal H s t p)

variable {s t : Fin n} {p : List (Fin n)}

theorem lift_chain (h : Chain (rho P x M) s t p) : Chain M s t p := by
  refine ⟨h.distinct, h.first, h.last, h.simple, ?_, ?_⟩
  · intro l r a b eq
    exact (skeleton P x M a b).symm.trans (h.edges l r a b eq)
  · intro a b c triple
    obtain ⟨left, right⟩ := h.heads a b c triple
    exact ⟨(survives left).2, (survives right).2⟩

theorem lift_inducing (h : Inducing (rho P x M) s t p) : Inducing M s t p := by
  refine ⟨lift_chain h.1, ?_⟩
  intro a b c triple
  have out := (survives (h.1.heads a b c triple).1).1
  rcases h.2 a b c triple with left | right
  · exact Or.inl (lift_reach out left).2
  · exact Or.inr (lift_reach out right).2

theorem maximal (criterion : MaximalityCriterion n) (old : MAG M)
    (anc : AncestralMarks (rho P x M)) : (rho P x M).HasSeparators := by
  apply (criterion _ anc).mpr
  intro a b absent q inducing
  rw [skeleton] at absent
  exact (criterion M old.1).mp old.2 a b absent q (lift_inducing inducing)

theorem minimal_subsequence (absent : M.adjacent s t = false) (h : Chain M s t p) :
    ∃ q, q.Sublist p ∧ Minimal M s t q := by
  classical
  induction size : p.length using Nat.strongRecOn generalizing p with
  | ind length ih =>
    by_cases shorter : ∃ q, q.Sublist p ∧ q.length < p.length ∧ Chain M s t q
    · obtain ⟨q, sub, lt, chain⟩ := shorter
      obtain ⟨r, sub', minimal⟩ := ih q.length (size ▸ lt) chain rfl
      exact ⟨r, sub'.trans sub, minimal⟩
    · exact ⟨p, List.Sublist.refl _, absent, h,
        fun q sub lt chain => shorter ⟨q, sub, lt, chain⟩⟩

/-- Complete turns a universally present head into a fixed mark. -/
theorem fixed_head (complete : TailWitnesses R P) (base : Consistent R P M)
    (all : ∀ G, Consistent R P G → G.arrowheadAt u v = true) : Head P u v := by
  have head := all M base
  have adj : M.adjacent u v = true := by
    unfold MarkedGraph.arrowheadAt at head
    unfold MarkedGraph.adjacent
    cases e : M.marks u v with
    | none => simp [e] at head
    | some _ => rfl
  rcases trichotomy ((base.agrees.adjacent u v).mpr adj) with tail | h | circle
  · cases (base.agrees.tail tail).symm.trans head
  · exact h
  · obtain ⟨G, g, tail⟩ := complete u v circle
    cases tail.symm.trans (all G g)

theorem internal_heads (criterion : EquivalenceCriterion n) (complete : TailWitnesses R P)
    (base : Consistent R P M) (minimal : Minimal M s t p) (triple : Triple p u v w) :
    Head P v u ∧ Head P v w := by
  have both : ∀ G, Consistent R P G →
      G.arrowheadAt v u = true ∧ G.arrowheadAt v w = true := by
    intro G g
    have same : M.SameSeparations G := fun a b z legal =>
      (base.mec a b z legal).trans (g.mec a b z legal).symm
    have transfer := ((criterion M G base.mag g.mag).mp same).2 s t p
    exact (transfer.mp minimal).2.1.heads u v w triple
  exact ⟨fixed_head complete base (fun G g => (both G g).1),
    fixed_head complete base (fun G g => (both G g).2)⟩

theorem preserve_minimal (criterion : EquivalenceCriterion n) (complete : TailWitnesses R P)
    (base : Consistent R P M) (free : ¬ Incoming P x) (minimal : Minimal M s t p) :
    Minimal (rho P x M) s t p := by
  have h := minimal.2.1
  have ag := agreement free base.agrees
  refine ⟨(skeleton P x M s t).trans minimal.1,
    ⟨h.distinct, h.first, h.last, h.simple, ?_, ?_⟩,
    fun q sub lt chain => minimal.2.2 q sub lt (lift_chain chain)⟩
  · intro l r a b eq
    exact (skeleton P x M a b).trans (h.edges l r a b eq)
  · intro a b c triple
    obtain ⟨left, right⟩ := internal_heads criterion complete base minimal triple
    exact ⟨ag.head left, ag.head right⟩

theorem minimal_iff (criterion : EquivalenceCriterion n) (complete : TailWitnesses R P)
    (base : Consistent R P M) (free : ¬ Incoming P x) :
    Minimal (rho P x M) s t p ↔ Minimal M s t p := by
  refine ⟨fun h => ?_, preserve_minimal criterion complete base free⟩
  have absent := (skeleton P x M s t).symm.trans h.1
  refine ⟨absent, lift_chain h.2.1, ?_⟩
  intro q sub lt chain
  obtain ⟨r, smaller, minimal⟩ := minimal_subsequence absent chain
  exact h.2.2 r (smaller.trans sub) (Nat.lt_of_le_of_lt smaller.length_le lt)
    (preserve_minimal criterion complete base free minimal).2.1

theorem consistent (bal : P.BalancedArrowheads) (complete : TailWitnesses R P)
    (maxCrit : MaximalityCriterion n) (eqCrit : EquivalenceCriterion n)
    (free : ¬ Incoming P x) (base : Consistent R P M) : Consistent R P (rho P x M) := by
  have anc := ancestral bal complete base free
  have mag : MAG (rho P x M) := ⟨anc, maximal maxCrit base.mag anc⟩
  have same := (eqCrit _ M mag base.mag).mpr
    ⟨skeleton P x M, fun _ _ _ => minimal_iff eqCrit complete base free⟩
  exact ⟨mag, fun a b z legal => (same a b z legal).trans (base.mec a b z legal),
    agreement free base.agrees⟩

/-- Appendix D, Lemma 29. No restrictions on the reference beyond
the separation agreement already in the input consistency proof. -/
theorem lemma29 (bal : P.BalancedArrowheads) (complete : TailWitnesses R P)
    (maxCrit : MaximalityCriterion n) (eqCrit : EquivalenceCriterion n) :
    ∀ a M, ¬ Incoming P a → Consistent R P M →
      ∃ N, Consistent R P N ∧ TailOnly.Reset P a M N :=
  fun a G free base => ⟨rho P a G, consistent bal complete maxCrit eqCrit free base,
    reset P a G⟩

end
end OpenCausalScience.Papers.WangZhou2026.Reset
