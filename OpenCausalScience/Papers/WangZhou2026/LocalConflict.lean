module
public import OpenCausalScience.Papers.WangZhou2026.TailOnly

/-! # Local conflicts in refinements of a PAG

Tian-Zuo Wang and Zhi-Hua Zhou (2026), https://arxiv.org/abs/2612.24476v1
Definitions 1 and 4–7, §4.3 Theorem 2, Appendix C.1.1 Lemmas 17–19,
C.1.4 Lemma 23 and D.4 Theorem 3. Lemma 16 concerns the earlier
branch algorithm and is not a premise of these arguments.

Correspondence with TailOnly (endpoint being tested first):
* Definition 4 uses ordered-edge states. Loop freedom gives consecutive
  distinctness, the transition excludes immediate returns, and reflexive
  reach gives the one-edge walk. No global simplicity test is needed.
* Definition 5 uses a repeated support for a singleton. ImpliesHead itself
  omits the neighbor tests on the support, and J accepts arbitrary seeds.
  The paper restricts seeds to neighbors. In the soundness proof an actual
  arrowhead already entails adjacency, even for the seeds.
* Definition 6 retains the nonempty guard, inequality in O and independent
  first neighbors for the internal vertices. Unbridged includes the outer
  bidirected edge and the no-chord condition of Definition 1.

The sole extra PAG input is the tail half of circle variability in the
original MEC. The witness may violate BK. No existence of a model of H
is required for the universal soundness statements. We prove the endpoint
conclusions, without implementing a rule scheduler.
-/

namespace OpenCausalScience.Papers.WangZhou2026.LocalConflict

set_option warningAsError true

open TailOnly
open WangQinZhou2023.LocalBackgroundKnowledge (PMG)
open Zhang2008OrientationRules.Orientations (Directed)
open MixedGraph (Reach)
open AliRichardsonSpirtes2009 (equivalent_adjacencies equivalent_unshielded_colliders)

@[expose] public section

variable {n : Nat} {R M : MarkedGraph n} {H : PMG n}
  {x a b v w t z : Fin n} {S : Neighbors n}

def CircleWitnesses (R : MarkedGraph n) (H : PMG n) : Prop :=
  ∀ a b, Circle H a b → ∃ N : MarkedGraph n, MAG N ∧ N.SameSeparations R ∧
    N.adjacent a b = true ∧ N.arrowheadAt a b = false

theorem witnesses_refine {P : PMG n} (p : CircleWitnesses R P) (r : Refines P H) :
    CircleWitnesses R H :=
  fun u y c => p u y (r.original c)

private theorem nearCircle (c : Circle H x v) : H.Adjacent x v := by
  unfold Circle at c
  simp [PMG.Adjacent, c]

private theorem nearTail (c : Tail H x v) : H.Adjacent x v := by
  unfold Tail at c
  simp [PMG.Adjacent, c]

private theorem nearHead (c : Head H x v) : H.Adjacent x v := by
  unfold Head at c
  simp [PMG.Adjacent, c]

private theorem rev (e : H.Adjacent x v) : H.Adjacent v x :=
  (H.same_adjacencies v x).trans e

private theorem diff (e : H.Adjacent x v) : x ≠ v := by
  rintro rfl
  simp [PMG.Adjacent, H.loop_free] at e

private theorem absent (g : Consistent R H M) (h : ¬ H.Adjacent x v) :
    M.adjacent x v = false := by
  cases e : M.adjacent x v with
  | false => rfl
  | true => exact False.elim (h ((g.agrees.adjacent x v).mpr e))

private theorem target (d : Directed M x v) : M.arrowheadAt v x = true := by
  unfold Directed at d
  simp [MarkedGraph.arrowheadAt, M.swap_marks x v, d, Prod.swap]

private theorem sourceTail (d : Directed M x v) : M.arrowheadAt x v = false := by
  unfold Directed at d
  simp [MarkedGraph.arrowheadAt, d]

private theorem outEdge (g : Consistent R H M) (e : H.Adjacent x v)
    (h : M.arrowheadAt x w = true) (l : M.arrowheadAt x v = false) :
    Directed M x v := by
  obtain ⟨⟨i, j⟩, marks⟩ := Option.isSome_iff_exists.mp ((g.agrees.adjacent x v).mp e)
  cases i with
  | true => simp [MarkedGraph.arrowheadAt, marks] at l
  | false =>
    cases j with
    | true => exact marks
    | false => cases h.symm.trans (g.mag.1.no_head_at_undirected marks)

private theorem fixedEdge (g : Consistent R H M) (d : H.Directed x v) :
    Directed M x v := by
  obtain ⟨⟨i, j⟩, marks⟩ := Option.isSome_iff_exists.mp
    ((g.agrees.adjacent x v).mp (nearTail d.1))
  have l := g.agrees.tail d.1
  have h := g.agrees.head d.2
  simp [MarkedGraph.arrowheadAt, marks] at l
  simp [MarkedGraph.arrowheadAt, M.swap_marks x v, marks, Prod.swap] at h
  subst i
  subst j
  exact marks

private theorem sameMEC {N : MarkedGraph n} (g : Consistent R H M)
    (f : N.SameSeparations R) : M.SameSeparations N :=
  fun u y k legal => (g.mec u y k legal).trans (f u y k legal).symm

/-- Transfer an unshielded collider to the tail witness to exclude it. -/
theorem uncovered (p : CircleWitnesses R H) (g : Consistent R H M)
    (c : Circle H x v) (ne : v ≠ w) (gap : ¬ H.Adjacent v w)
    (h : M.arrowheadAt x w = true) : M.arrowheadAt x v = false := by
  have e : H.Adjacent x w := by
    apply (g.agrees.adjacent x w).mpr
    cases m : M.marks x w with
    | none => simp [MarkedGraph.arrowheadAt, m] at h
    | some pair => simp [MarkedGraph.adjacent, m]
  cases l : M.arrowheadAt x v with
  | false => rfl
  | true =>
    obtain ⟨N, mag, eqv, _, tail⟩ := p x v c
    have col : M.UnshieldedCollider v x w :=
      ⟨diff (rev (nearCircle c)), ne, diff e,
       (g.agrees.adjacent v x).mp (rev (nearCircle c)), (g.agrees.adjacent x w).mp e,
       absent g gap, by simp [MarkedGraph.collider, l, h]⟩
    have bad := (equivalent_unshielded_colliders g.mag.2 mag.2 (sameMEC g eqv) v x w).mp col
    simp [MarkedGraph.UnshieldedCollider, MarkedGraph.collider, tail] at bad

/-- A nonempty directed walk, retaining the final edge. -/
def Desc (M : MarkedGraph n) (x z : Fin n) :=
  ∃ y, Reach (Directed M) x y ∧ Directed M y z

private theorem reachOf (d : Desc M x z) : Reach (Directed M) x z := by
  obtain ⟨_, r, e⟩ := d
  exact .extend r e

private theorem exclude (g : Consistent R H M) (d : Desc M x z)
    (s : M.arrowheadAt x z = true ∨ z = x) : False := by
  rcases s with h | rfl
  · exact g.mag.1.no_head_into_ancestor (reachOf d) h
  · obtain ⟨_, r, e⟩ := d
    exact g.mag.1.no_head_into_ancestor r (target e)

private theorem propagate {α : Type} {L : α → α → Prop} {i j : α}
    (K : α → Prop) (path : Reach L i j) (init : K i)
    (step : ∀ s t, L s t → K s → K t) : K j := by
  revert init
  induction path with
  | refl => exact id
  | extend _ e ih => exact fun start => step _ _ e (ih start)

private theorem chain (r : Reach (Directed M) x a) (d : Desc M a z) : Desc M x z := by
  obtain ⟨y, path, edge⟩ := d
  refine ⟨y, ?_, edge⟩
  exact propagate (Reach (Directed M) x) path r (fun _ _ e prev => .extend prev e)

/-- Lemma 17, with the last directed edge as induction invariant. -/
theorem lemma17 (p : CircleWitnesses R H) (g : Consistent R H M)
    (first : Directed M x t) (walk : U H x t z) : Desc M x z := by
  obtain ⟨_, y, path⟩ := walk
  refine ⟨y, propagate (fun q : Fin n × Fin n =>
    Reach (Directed M) x q.1 ∧ Directed M q.1 q.2) path ⟨.refl x, first⟩ ?_⟩
  intro i j step ih
  obtain ⟨eq, fw, ne, test⟩ := step
  have edge : Directed M i.1 j.1 := by
    rw [← eq]
    exact ih.2
  refine ⟨.extend ih.1 edge, ?_⟩
  rcases fw.1 with c | l
  · apply outEdge g (nearCircle c) (target edge)
    rcases test with gap | l
    · exact uncovered p g c (Ne.symm ne) (fun e => gap (rev e)) (target edge)
    · exact g.agrees.tail l
  · exact outEdge g (nearTail l) (target edge) (g.agrees.tail l)

/-- Lemma 18. The left outer vertex cannot be reached, so the first
internal vertex receives a head from the left. Propagate it to the right. -/
theorem lemma18 (p : CircleWitnesses R H) (g : Consistent R H M)
    (outer : ∀ u, S u → M.arrowheadAt x u = true ∨ u = x)
    {D : Neighbors n} (below : ∀ u, D u → Desc M x u) :
    ¬ Unbridged H S D := by
  rintro ⟨m, f, size, left, right, _, _, _, _, inside, simple⟩
  have desc : ∀ i, 1 ≤ i → i ≤ m → Desc M x (f i) :=
    fun i lo hi => below _ (inside i lo hi).2.1
  have start : M.arrowheadAt (f 1) (f 0) = true := by
    have d := desc 1 (by omega) (by omega)
    obtain ⟨_, _, last⟩ := d
    cases l : M.arrowheadAt (f 1) (f 0) with
    | true => rfl
    | false =>
      have e := outEdge g (nearCircle (inside 1 (by omega) (by omega)).2.2.1)
        (target last) l
      exact False.elim (exclude g ⟨_, reachOf (desc 1 (by omega) (by omega)), e⟩
        (outer _ left))
  have advance : ∀ i, 1 ≤ i → i ≤ m → M.arrowheadAt (f i) (f (i-1)) = true →
      Directed M (f i) (f (i+1)) := by
    intro i lo hi h
    have pair := simple (i-1) (i+1) (by omega) (by omega)
    have gap : ¬ H.Adjacent (f (i+1)) (f (i-1)) := by
      intro e
      obtain ⟨a₀, b₀⟩ := pair.2 (by omega) (rev e)
      omega
    have c := (inside i lo hi).2.2.2
    exact outEdge g (nearCircle c) h (uncovered p g c (Ne.symm pair.1) gap h)
  have heads : ∀ k, k < m → M.arrowheadAt (f (k+1)) (f k) = true := by
    intro k
    induction k with
    | zero => exact fun _ => start
    | succ k ih =>
      intro hk
      exact target (advance (k+1) (by omega) (by omega) (ih (by omega)))
  have h := heads (m-1) (by omega)
  rw [show m-1+1 = m by omega] at h
  exact exclude g ⟨_, reachOf (desc m (by omega) (by omega)),
    advance m (by omega) (by omega) h⟩ (outer _ right)

theorem impliesHead_sound (p : CircleWitnesses R H) (g : Consistent R H M)
    (ha : M.arrowheadAt x a = true) (hb : M.arrowheadAt x b = true)
    (imp : ImpliesHead H x a b v) : M.arrowheadAt x v = true := by
  obtain ⟨e, _, _, why⟩ := imp
  have support : ∀ u, u = a ∨ u = b → M.arrowheadAt x u = true := by
    rintro u (rfl | rfl)
    · exact ha
    · exact hb
  have outer : ∀ u, u = a ∨ u = b ∨ Head H x u ∨ u = x →
      M.arrowheadAt x u = true ∨ u = x := by
    rintro u (rfl | rfl | h | h)
    · exact .inl ha
    · exact .inl hb
    · exact .inl (g.agrees.head h)
    · exact .inr h
  cases l : M.arrowheadAt x v with
  | true => rfl
  | false =>
    exfalso
    have d := outEdge g e ha l
    rcases why with ⟨_, u, mem, _, edge⟩ | ⟨u, walk, mem⟩ | path
    · exact g.mag.1.no_head_into_ancestor
        (.extend (.extend (.refl x) d) (fixedEdge g edge)) (support u mem)
    · exact exclude g (lemma17 p g d walk) (outer u mem)
    · exact lemma18 (S := fun u => u = a ∨ u = b ∨ Head H x u ∨ u = x)
        (D := U H x v) p g outer (fun _ walk => lemma17 p g d walk) path

theorem j_sound (p : CircleWitnesses R H) (g : Consistent R H M)
    (seed : ∀ u, S u → M.arrowheadAt x u = true) (j : J H x S v) :
    M.arrowheadAt x v = true :=
  least (K := fun u => M.arrowheadAt x u = true) seed (fun _ h => g.agrees.head h)
    (fun _ _ _ => impliesHead_sound p g) j

theorem outgoing (p : CircleWitnesses R H) (g : Consistent R H M)
    (heads : ∀ u, S u → M.arrowheadAt x u = true)
    (nonempty : ∃ u, S u) (o : O H x S v) : Directed M x v := by
  obtain ⟨u, mem⟩ := nonempty
  rcases o with l | ⟨c, y, hy, ne, gap⟩
  · exact outEdge g (nearTail l) (heads u mem) (g.agrees.tail l)
  · exact outEdge g (nearCircle c) (heads u mem)
      (uncovered p g c (Ne.symm ne) gap (heads y hy))

theorem noConflict (p : CircleWitnesses R H) (g : Consistent R H M)
    (seed : ∀ u, S u → M.arrowheadAt x u = true) : ¬ Conflict H x S := by
  rintro ⟨someQ, bad⟩
  have heads : ∀ u, J H x S u → M.arrowheadAt x u = true :=
    fun _ j => j_sound p g seed j
  have out : ∀ u, O H x (J H x S) u → Directed M x u :=
    fun _ o => outgoing p g heads someQ o
  rcases bad with ⟨u, o, l⟩ | ⟨u, j, o⟩ | path
  · cases (target (out u o)).symm.trans (g.agrees.tail l)
  · cases (heads u j).symm.trans (sourceTail (out u o))
  · refine lemma18 (x := x) (S := fun u => J H x S u ∨ u = x)
      (D := fun z => ∃ y, O H x (J H x S) y ∧ U H x y z) p g ?_ ?_ path
    · exact fun u h => Or.imp (heads u) id h
    · rintro _ ⟨y, o, walk⟩
      exact lemma17 p g (out y o) walk

/-- Exact type of TailOnly.Inputs.lemma19 for use in TailOnly.theorem3. -/
theorem lemma19 (p : CircleWitnesses R H) :
    ∀ a (S : Neighbors n) (M : MarkedGraph n), (∀ b, S b → H.Adjacent a b) →
      Consistent R H M → (∀ b, S b → M.arrowheadAt a b = true) → ¬ Conflict H a S :=
  fun _ _ _ _ g seed => noConflict p g seed

theorem r12_in (g : Consistent R H M) (inc : Incoming H x) (e : E H x v) :
    M.arrowheadAt x v = true := by
  obtain ⟨_, h⟩ := inc
  cases l : M.arrowheadAt x v with
  | true => rfl
  | false =>
    cases (target (outEdge g (nearCircle e.1) (g.agrees.head h) l)).symm.trans
      (g.agrees.tail e.2)

theorem r12_out (g : Consistent R H M) (inc : Incoming H x) (l : Tail H x v) :
    Directed M x v := by
  obtain ⟨_, h⟩ := inc
  exact outEdge g (nearTail l) (g.agrees.head h) (g.agrees.tail l)

theorem r15_i (p : CircleWitnesses R H) (g : Consistent R H M)
    (_c : Circle H x v) (j : J H x (emptySet n) v) : M.arrowheadAt x v = true :=
  j_sound p g (S := emptySet n) (fun _ h => False.elim h) j

theorem r16_i (p : CircleWitnesses R H) (g : Consistent R H M)
    (_c : Circle H x v) (bad : Conflict H x (fun u => u = v)) :
    M.arrowheadAt x v = false := by
  cases h : M.arrowheadAt x v with
  | false => rfl
  | true =>
    exfalso
    refine noConflict p g (S := fun u => u = v) (x := x) ?_ bad
    intro u eq
    subst u
    exact h

def F (H : PMG n) (x : Fin n) (Y : Neighbors n) : Neighbors n :=
  fun u => H.Adjacent x u ∧ ∃ y, U H x u y ∧ Y y

theorem conflict_reaches (p : CircleWitnesses R H) (g : Consistent R H M)
    (inc : Incoming H x) (bad : Conflict H x (F H x S)) :
    ∃ y, S y ∧ Desc M x y := by
  apply Classical.byContradiction
  intro none
  obtain ⟨_, h⟩ := inc
  refine noConflict p g (S := F H x S) (x := x) ?_ bad
  rintro u ⟨e, y, walk, mem⟩
  cases l : M.arrowheadAt x u with
  | true => rfl
  | false =>
    exact False.elim (none ⟨y, mem, lemma17 p g (outEdge g e (g.agrees.head h) l) walk⟩)

theorem r15_ii (p : CircleWitnesses R H) (g : Consistent R H M)
    (c : Circle H a b) (_ne : x ≠ a) (inc : Incoming H x)
    (bad : Conflict H x (F H x (fun u => u = a)))
    (test : Tail H b a ∨ ∃ y, U H a b y ∧ (Head H x y ∨ y = x)) :
    M.arrowheadAt a b = true := by
  obtain ⟨y, hy, d⟩ := conflict_reaches p g inc bad
  change y = a at hy
  subst y
  cases l : M.arrowheadAt a b with
  | true => rfl
  | false =>
    have r := reachOf d
    obtain ⟨_, _, last⟩ := d
    have edge := outEdge g (nearCircle c) (target last) l
    rcases test with t' | ⟨_, walk, mem⟩
    · cases (target edge).symm.trans (g.agrees.tail t')
    · exact False.elim (exclude g (chain r (lemma17 p g edge walk))
        (Or.imp (fun h => g.agrees.head h) id mem))

/-- Definition 7, retaining the witness r. -/
def Pattern (H : PMG n) (u v x f r : Fin n) : Prop :=
  f ≠ u ∧ f ≠ v ∧ Head H f u ∧ Forward H f v ∧ Head H v f ∧
  r ≠ v ∧ Circle H f r ∧ ¬ H.Adjacent r v ∧
  ∃ y, Reach H.Directed r y ∧ (Head H x y ∨ y = x)

def Y (H : PMG n) (u v x : Fin n) : Neighbors n :=
  fun f => ∃ r, Pattern H u v x f r

variable {u f r : Fin n}

/-- The length-three collider-path obstruction in Lemma 23, directly by
separation. A separator contains f and excludes u in M. In the tail
witness N it activates either r,u,v or r,f,u,v. -/
private theorem obstruction (p : CircleWitnesses R H) (g : Consistent R H M)
    (c : Circle H u v) (h : M.arrowheadAt u v = true)
    (pat : Pattern H u v x f r) (fr : M.arrowheadAt f r = true)
    (uf : M.arrowheadAt u f = true) (fv : Directed M f v) : False := by
  obtain ⟨fu, fnv, head, _, far, rv, circ, gap, _⟩ := pat
  have rf := rev (nearCircle circ)
  have uv := nearCircle c
  have ru : r ≠ u := fun eq => gap (eq.symm ▸ uv)
  have nr := diff rf
  have nu := diff uv
  have first := (g.agrees.adjacent r f).mp rf
  have middle := (g.agrees.adjacent f u).mp (nearHead head)
  have last := (g.agrees.adjacent u v).mp uv
  have missing := absent g gap
  obtain ⟨k, legal, sep⟩ := g.mag.2 r v rv missing
  have on := M.noncollider_in_separator nr rv fnv first
    ((g.agrees.adjacent f v).mp (rev (nearHead far)))
    (by simp [MarkedGraph.collider, sourceTail fv]) sep
  have off : MarkedGraph.conditioned k u = false := by
    cases hu : MarkedGraph.conditioned k u with
    | false => rfl
    | true =>
      exfalso
      apply sep
      refine ⟨[r,f,u,v], by simp [nr, ru, rv, fu, fnv, nu], rfl, rfl, ?_⟩
      simp [MarkedGraph.activePath, first, middle, last, MarkedGraph.collider,
        fr, g.agrees.head head, uf, h, M.activated_of_conditioned k f on,
        M.activated_of_conditioned k u hu]
  obtain ⟨N, mag, eqv, lastN, tail⟩ := p u v c
  have same := sameMEC g eqv
  have adj := equivalent_adjacencies g.mag.2 mag.2 same
  have sepN := (same r v k legal).mp sep
  cases shortcut : M.adjacent r u with
  | true =>
    have onU := N.noncollider_in_separator ru rv nu ((adj r u).symm.trans shortcut)
      lastN (by simp [MarkedGraph.collider, tail]) sepN
    cases off.symm.trans onU
  | false =>
    have triple : M.UnshieldedCollider r f u :=
      ⟨nr, ru, fu, first, middle, shortcut,
        by simp [MarkedGraph.collider, fr, g.agrees.head head]⟩
    obtain ⟨_, _, _, firstN, middleN, _, col⟩ :=
      (equivalent_unshielded_colliders g.mag.2 mag.2 same r f u).mp triple
    have nc : N.collider f u v = false := by simp [MarkedGraph.collider, tail]
    apply sepN
    refine ⟨[r,f,u,v], by simp [nr, ru, rv, fu, fnv, nu], rfl, rfl, ?_⟩
    simp [MarkedGraph.activePath, firstN, middleN, lastN, col, nc, off,
      N.activated_of_conditioned k f on]

private theorem followFixed (g : Consistent R H M) (path : Reach H.Directed a b)
    (d : Desc M x a) : Desc M x b :=
  propagate (Desc M x) path d (fun _ _ e prev => ⟨_, reachOf prev, fixedEdge g e⟩)

theorem lemma23 (p : CircleWitnesses R H) (g : Consistent R H M)
    (c : Circle H u v) (_hv : Head H v u) (h : M.arrowheadAt u v = true)
    (pat : Pattern H u v x f r) : Directed M f r ∧ ¬ Reach (Directed M) x f := by
  have data := pat
  obtain ⟨_, _, head, fw, _, rv, circ, gap, y, path, mem⟩ := data
  have hf := g.agrees.head head
  have edge : Directed M f r := by
    apply outEdge g (nearCircle circ) hf
    cases fr : M.arrowheadAt f r with
    | false => rfl
    | true =>
      exfalso
      have fv : Directed M f v := by
        rcases fw.1 with cv | tv
        · exact outEdge g (nearCircle cv) hf
            (uncovered p g cv (Ne.symm rv) (fun e => gap (rev e)) fr)
        · exact outEdge g (nearTail tv) hf (g.agrees.tail tv)
      cases uf : M.arrowheadAt u f with
      | true => exact obstruction p g c h pat fr uf fv
      | false =>
        have step := outEdge g (rev (nearHead head)) h uf
        exact g.mag.1.no_head_into_ancestor (.extend (.extend (.refl u) step) fv) h
  refine ⟨edge, fun reach => ?_⟩
  exact exclude g (followFixed g path (x := x) ⟨f, reach, edge⟩)
    (Or.imp (fun l => g.agrees.head l) id mem)

theorem r16_ii (p : CircleWitnesses R H) (g : Consistent R H M)
    (c : Circle H u v) (hv : Head H v u) (inc : Incoming H x)
    (test : Y H u v x x ∨ Conflict H x (F H x (Y H u v x))) :
    M.arrowheadAt u v = false := by
  cases h : M.arrowheadAt u v with
  | false => rfl
  | true =>
    exfalso
    rcases test with ⟨_, pat⟩ | bad
    · exact (lemma23 p g c hv h pat).2 (.refl x)
    · obtain ⟨_, ⟨_, pat⟩, d⟩ := conflict_reaches p g inc bad
      exact (lemma23 p g c hv h pat).2 (reachOf d)

end
end OpenCausalScience.Papers.WangZhou2026.LocalConflict
