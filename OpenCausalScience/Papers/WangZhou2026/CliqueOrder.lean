module
public import Std

/-! # Extending specified directions on a chordal graph

Tian-Zuo Wang and Zhi-Hua Zhou (2026), https://arxiv.org/pdf/2612.24476v1,
Appendix D.2, Lemma 33 (p. 61), applied in Appendix D.3, Lemma 34.

We use the uncovered-walk characterization of chordality (see the shortest
chord and repetition argument in the paper just before Appendix D). A hole
violates it by deleting its closing edge. Conversely, in a violating walk
a shortest chord gives a hole, or a repeated vertex gives a shorter closed
segment whose last edge can be removed. Immediate returns and triangles
are excluded by the local conditions.

Instead of counting selected neighbors, maximize their set by inclusion,
breaking ties by the input rank. We prove the needed elimination property
directly. The selected boundary of each remaining component stays a clique.
-/

namespace OpenCausalScience.Papers.WangZhou2026.CliqueOrder

@[expose] public section

variable {V : Type} {E D : V → V → Prop} {P : V → Prop}

/-- An uncovered walk from a through b to w, with at least two edges.
P restricts only internal vertices. -/
inductive Uncovered (E : V → V → Prop) (P : V → Prop) (w : V) : V → V → Prop
  | last {a b} : E a b → P b → E b w → a ≠ w → ¬ E a w → Uncovered E P w a b
  | step {a b c} : E a b → P b → a ≠ c → ¬ E a c →
      Uncovered E P w b c → Uncovered E P w a b

/-- No uncovered walk of length at least two has adjacent endpoints.
Quantifying over internal restrictions includes the unrestricted case. -/
def Chordal (E : V → V → Prop) : Prop :=
  ∀ (P : V → Prop) (w a b : V), Uncovered E P w a b → ¬ E a w

/-- A topological numbering is the finite DAG certificate. -/
def Acyclic (D : V → V → Prop) : Prop :=
  ∃ r : V → Nat, ∀ u v, D u v → r u < r v

def Shielded (E D : V → V → Prop) : Prop :=
  ∀ u v w, D u v → D w v → u ≠ w → E u w

/-- The prohibition on U → V − W with nonadjacent endpoints. -/
def NoOpenTriple (E D : V → V → Prop) : Prop :=
  ∀ u v w, D u v → E v w → ¬ D v w → ¬ D w v → u ≠ w → E u w

def Forward (E : V → V → Prop) (r : V → Nat) (x y : V) : Prop :=
  E x y ∧ r x < r y

private inductive Reach (E : V → V → Prop) (P : V → Prop) (w : V) : V → Prop
  | last {x} : P x → E x w → Reach E P w x
  | step {x y} : P x → E x y → Reach E P w y → Reach E P w x

private def Short (E : V → V → Prop) (P : V → Prop) (w x : V) : Prop :=
  E x w ∨ ∃ y, Uncovered E P w x y

private theorem prepend {w x a b : V} (xw : x ≠ w)
    (t : Uncovered E P w a b) (pa : P a) (xa : E x a) : Short E P w x := by
  by_cases h : E x w
  · exact .inl h
  induction t with
  | @last a b ab pb bw aw naw =>
    by_cases e : x = b
    · exact .inl (e.symm ▸ bw)
    by_cases k : E x b
    · exact .inr ⟨b, .last k pb bw xw h⟩
    exact .inr ⟨a, .step xa pa e k (.last ab pb bw aw naw)⟩
  | @step a b c ab pb ac nac tail ih =>
    by_cases e : x = b
    · subst x
      exact .inr ⟨c, tail⟩
    by_cases k : E x b
    · exact ih pb k
    exact .inr ⟨a, .step xa pa e k (.step ab pb ac nac tail)⟩

private theorem shorten {w x : V} (out : ¬ P w) (t : Reach E P w x) :
    Short E P w x := by
  induction t with
  | last _ e => exact .inl e
  | @step x y px xy tail ih =>
    have py : P y := by cases tail <;> assumption
    have ne : x ≠ w := fun e => out (e ▸ px)
    rcases ih with yw | ⟨z, path⟩
    · by_cases xw : E x w
      · exact .inl xw
      exact .inr ⟨y, .last xy py yw ne xw⟩
    exact prepend ne path py xy

-- A common neighbor of the endpoints sees every internal vertex.
private theorem fan (ch : Chordal E) {w x y : V} (t : Uncovered E P w x y)
    (px : P x) :
    ∃ z, P z ∧ E z w ∧ ∀ a, ¬ P a → E a x → E a w → E a z := by
  have advance : ∀ {u v}, Uncovered E P w u v → P u →
      ∀ a, ¬ P a → E a u → E a w → E a v := by
    intro u v path pu a ha au aw
    have pv : P v := by cases path <;> assumption
    by_cases av : E a v
    · exact av
    exact False.elim (ch P w a u (.step au pu (fun e => ha (e.symm ▸ pv)) av path) aw)
  induction t with
  | @last x y xy py yw ne n =>
    exact ⟨y, py, yw, advance (.last xy py yw ne n) px⟩
  | @step x y z xy py ne n tail ih =>
    obtain ⟨b, pb, bw, hb⟩ := ih py
    exact ⟨b, pb, bw, fun a ha ax aw =>
      hb a ha (advance (.step xy py ne n tail) px a ha ax aw) aw⟩

private def Boundary (E : V → V → Prop) (P : V → Prop) : Prop :=
  ∀ x a b, ¬ P a → ¬ P b → Reach E P a x → Reach E P b x → a ≠ b → E a b

private def Includes (E : V → V → Prop) (P : V → Prop) (x y : V) : Prop :=
  ∀ a, ¬ P a → E a x → E a y

private def Better (E : V → V → Prop) (P : V → Prop) (r : V → Nat) (x y : V) : Prop :=
  Includes E P x y ∧ (Includes E P y x → r y < r x)

private theorem maximal {R : V → V → Prop} (irr : ∀ x, ¬ R x x)
    (tr : ∀ x y z, R x y → R y z → R x z)
    (l : List V) (nonempty : ∃ x, x ∈ l) : ∃ x ∈ l, ∀ y ∈ l, ¬ R x y := by
  induction l with
  | nil => simp at nonempty
  | cons a l ih =>
    by_cases h : ∃ x, x ∈ l
    · obtain ⟨x, hx, mx⟩ := ih h
      by_cases xa : R x a
      · refine ⟨a, List.mem_cons.mpr (.inl rfl), ?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · exact irr _
        exact fun ay => mx y m (tr _ _ _ xa ay)
      refine ⟨x, List.mem_cons.mpr (.inr hx), ?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl | m
      · exact xa
      exact mx y m
    refine ⟨a, List.mem_cons.mpr (.inl rfl), ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | m
    · exact irr _
    exact False.elim (h ⟨y, m⟩)

private theorem chooseVertex (E : V → V → Prop) (r : V → Nat)
    (l : List V) (cover : ∀ x, P x ↔ x ∈ l) (someP : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, P y → ¬ Better E P r x y := by
  have irr : ∀ x, ¬ Better E P r x x :=
    fun _ h => Nat.lt_irrefl _ (h.2 h.1)
  have tr : ∀ x y z, Better E P r x y → Better E P r y z → Better E P r x z := by
    intro x y z xy yz
    refine ⟨fun a ha ax => yz.1 a ha (xy.1 a ha ax), fun zx => ?_⟩
    exact Nat.lt_trans (yz.2 (fun a ha az => xy.1 a ha (zx a ha az)))
      (xy.2 (fun a ha ay => zx a ha (yz.1 a ha ay)))
  obtain ⟨u, pu⟩ := someP
  obtain ⟨x, hx, mx⟩ := maximal irr tr l ⟨u, (cover u).mp pu⟩
  exact ⟨x, (cover x).mpr hx, fun y py => mx y ((cover y).mp py)⟩

private theorem seesBoundary (sym : ∀ u v, E u v → E v u) (ch : Chordal E)
    (bd : Boundary E P) {r : V → Nat} {x w : V} (px : P x)
    (best : ∀ y, P y → ¬ Better E P r x y) (hw : ¬ P w)
    (walk : Reach E P w x) : E x w := by
  rcases shorten hw walk with xw | ⟨y, path⟩
  · exact xw
  obtain ⟨z, pz, zw, hz⟩ := fan ch path px
  by_cases xw : E x w
  · exact xw
  apply False.elim
  apply best z pz
  refine ⟨?_, fun back => False.elim (xw (sym _ _ (back w hw (sym _ _ zw))))⟩
  intro a ha ax
  have ne : a ≠ w := fun e => xw (sym _ _ (e ▸ ax))
  exact hz a ha ax (bd x a w ha hw (.last px (sym _ _ ax)) walk ne)

private theorem liftReach {Q : V → Prop} (sub : ∀ u, Q u → P u)
    {x w : V} (t : Reach E Q w x) : Reach E P w x := by
  induction t with
  | last h e => exact .last (sub _ h) e
  | step h e _ ih => exact .step (sub _ h) e ih

private theorem joinReach (sym : ∀ u v, E u v → E v u)
    {x a b : V} (pa : P a) (t : Reach E P a x) (s : Reach E P b x) :
    Reach E P b a := by
  induction t with
  | last _ e => exact .step pa (sym _ _ e) s
  | step _ e tail ih =>
    have py := (show ∀ {y}, Reach E P a y → P y from by
      intro y h
      cases h <;> assumption) tail
    exact ih (.step py (sym _ _ e) s)

private theorem nextBoundary (sym : ∀ u v, E u v → E v u)
    (bd : Boundary E P) {x : V} (px : P x)
    (sees : ∀ w, ¬ P w → Reach E P w x → E x w) :
    Boundary E (fun y => P y ∧ y ≠ x) := by
  intro y a b ha hb ta tb ne
  have ra : Reach E P a y := liftReach (fun _ h => h.1) ta
  have rb : Reach E P b y := liftReach (fun _ h => h.1) tb
  by_cases pa : P a
  · have eq : a = x := Classical.byContradiction fun h => ha ⟨pa, h⟩
    subst a
    exact sees b (fun pb => hb ⟨pb, Ne.symm ne⟩) (joinReach sym px ra rb)
  by_cases pb : P b
  · have eq : b = x := Classical.byContradiction fun h => hb ⟨pb, h⟩
    subst b
    exact sym _ _ (sees a pa (joinReach sym px rb ra))
  exact bd y a b pa pb ra rb ne

private def Closed (D : V → V → Prop) (P : V → Prop) : Prop :=
  ∀ u v, P u → D u v → P v

private theorem source (sym : ∀ u v, E u v → E v u)
    (shield : Shielded E D) (triple : NoOpenTriple E D)
    (closed : Closed D P) {r : V → Nat} (inc : ∀ u v, D u v → r u < r v)
    {x : V} (best : ∀ y, P y → ¬ Better E P r x y) :
    ∀ u, P u → ¬ D u x := by
  intro u pu ux
  apply best u pu
  refine ⟨?_, fun _ => inc u x ux⟩
  intro a ha ax
  have ne : u ≠ a := fun e => ha (e ▸ pu)
  have px := closed u x pu ux
  apply sym
  by_cases d : D a x
  · exact shield u x a ux d ne
  exact triple u x a ux (sym _ _ ax) (fun xa => ha (closed x a px xa)) d ne

-- Rank zero represents the entire already selected prefix.
private structure Extension (E D : V → V → Prop) (P : V → Prop) (f : V → Nat) : Prop where
  zero : ∀ u, ¬ P u → f u = 0
  pos : ∀ u, P u → 0 < f u
  distinct : ∀ u v, P u → P v → u ≠ v → f u ≠ f v
  preserves : ∀ u v, P v → D u v → f u < f v
  clique : ∀ u v w, P v → Forward E f u v → Forward E f w v → u ≠ w → E u w

private theorem extend (sym : ∀ u v, E u v → E v u) (bd : Boundary E P)
    {x : V} (px : P x) (src : ∀ u, P u → ¬ D u x)
    {f : V → Nat} (ext : Extension E D (fun y => P y ∧ y ≠ x) f) :
    ∃ g, Extension E D P g := by
  classical
  let g := fun u => if P u then f u + 1 else 0
  have inside : ∀ u, P u → g u = f u + 1 := fun _ h => ite_eq_left h
  have outside : ∀ u, ¬ P u → g u = 0 := fun _ h => ite_eq_right h
  have fx : f x = 0 := ext.zero x (fun h => h.2 rfl)
  have early : ∀ u, g u < g x → ¬ P u := by
    intro u lt pu
    rw [inside u pu, inside x px, fx] at lt
    omega
  have transfer : ∀ u v, P v → v ≠ x → g u < g v → f u < f v := by
    intro u v pv ne lt
    by_cases pu : P u
    · rw [inside u pu, inside v pv] at lt
      omega
    rw [ext.zero u (fun h => pu h.1)]
    exact ext.pos v ⟨pv, ne⟩
  refine ⟨g, outside, ?_, ?_, ?_, ?_⟩
  · intro u pu
    rw [inside u pu]
    omega
  · intro u v pu pv ne
    rw [inside u pu, inside v pv]
    by_cases ux : u = x
    · subst u
      have h := ext.pos v ⟨pv, Ne.symm ne⟩
      omega
    by_cases vx : v = x
    · subst v
      have h := ext.pos u ⟨pu, ux⟩
      omega
    have h := ext.distinct u v ⟨pu, ux⟩ ⟨pv, vx⟩ ne
    omega
  · intro u v pv uv
    rw [inside v pv]
    by_cases pu : P u
    · have ne : v ≠ x := fun e => src u pu (e ▸ uv)
      rw [inside u pu]
      exact Nat.succ_lt_succ (ext.preserves u v ⟨pv, ne⟩ uv)
    rw [outside u pu]
    omega
  · intro u v w pv uv wv ne
    by_cases vx : v = x
    · subst v
      exact bd x u w (early u uv.2) (early w wv.2)
        (.last px (sym _ _ uv.1)) (.last px (sym _ _ wv.1)) ne
    exact ext.clique u v w ⟨pv, vx⟩ ⟨uv.1, transfer u v pv vx uv.2⟩
      ⟨wv.1, transfer w v pv vx wv.2⟩ ne

private theorem smaller [DecidableEq V] (x : V) (l : List V) (hx : x ∈ l) :
    (l.filter (fun y => decide (y ≠ x))).length < l.length := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    by_cases h : y = x
    · subst y
      have skip : ¬ (decide (x ≠ x) = true) := by simp
      rw [List.filter_cons, ite_eq_right skip, List.length_cons]
      apply Nat.lt_succ_of_le
      apply List.length_filter_le
    have m : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm h)
    have keep : decide (y ≠ x) = true := decide_eq_true h
    rw [List.filter_cons, ite_eq_left keep, List.length_cons, List.length_cons]
    exact Nat.succ_lt_succ (ih m)

private theorem build (sym : ∀ u v, E u v → E v u) (ch : Chordal E)
    (shield : Shielded E D) (triple : NoOpenTriple E D)
    {r : V → Nat} (inc : ∀ u v, D u v → r u < r v)
    (fuel : Nat) (l : List V) (bound : l.length ≤ fuel)
    (cover : ∀ x, P x ↔ x ∈ l) (bd : Boundary E P) (closed : Closed D P) :
    ∃ f, Extension E D P f := by
  classical
  induction fuel generalizing l P with
  | zero =>
    have empty : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    have no : ∀ x, ¬ P x := by simp [cover, empty]
    exact ⟨fun _ => 0, fun _ _ => rfl, fun x h => (no x h).elim,
      fun x _ h => (no x h).elim, fun _ x h => (no x h).elim,
      fun _ x _ h => (no x h).elim⟩
  | succ n ih =>
    by_cases h : ∃ x, P x
    · obtain ⟨x, px, best⟩ := chooseVertex E r l cover h
      have src := source sym shield triple closed inc best
      have sees : ∀ w, ¬ P w → Reach E P w x → E x w :=
        fun _ => seesBoundary sym ch bd px best
      let Q := fun y => P y ∧ y ≠ x
      let rest := l.filter (fun y => decide (y ≠ x))
      have small : rest.length < l.length := smaller x l ((cover x).mp px)
      have cov : ∀ y, Q y ↔ y ∈ rest := by
        intro y
        simp [Q, rest, cover]
      have cl : Closed D Q := by
        intro u v hu uv
        exact ⟨closed u v hu.1 uv, fun e => src u hu.1 (e ▸ uv)⟩
      obtain ⟨f, ext⟩ := ih (P := Q) rest (by omega) cov (nextBoundary sym bd px sees) cl
      exact extend sym bd px src ext
    have no : ∀ x, ¬ P x := fun x px => h ⟨x, px⟩
    exact ⟨fun _ => 0, fun _ _ => rfl, fun x p => (no x p).elim,
      fun x _ p => (no x p).elim, fun _ x p => (no x p).elim,
      fun _ x _ p => (no x p).elim⟩

/-- Wang and Zhou (2026), Lemma 33, with a strict total vertex numbering.
The finite enumeration may contain duplicates. The forward edges are
acyclic, orient exactly the skeleton, extend D and have shielded parents. -/
theorem lemma33 (vertices : List V) (finite : ∀ x, x ∈ vertices)
    (sym : ∀ u v, E u v → E v u) (simple : ∀ u, ¬ E u u) (ch : Chordal E)
    (specified : ∀ u v, D u v → E u v) (acyclic : Acyclic D)
    (shield : Shielded E D) (triple : NoOpenTriple E D) :
    ∃ f : V → Nat, (∀ u v, u ≠ v → f u ≠ f v) ∧
      Acyclic (Forward E f) ∧
      (∀ u v, E u v ↔ Forward E f u v ∨ Forward E f v u) ∧
      (∀ u v, D u v → Forward E f u v) ∧ Shielded E (Forward E f) := by
  obtain ⟨r, inc⟩ := acyclic
  have cover : ∀ x, True ↔ x ∈ vertices := fun x => ⟨fun _ => finite x, fun _ => trivial⟩
  have bd : Boundary E (fun _ => True) := fun _ _ _ h => (h trivial).elim
  have cl : Closed D (fun _ => True) := fun _ _ _ _ => trivial
  obtain ⟨f, ext⟩ := build (P := fun _ => True) sym ch shield triple inc vertices.length vertices
    (Nat.le_refl _) cover bd cl
  refine ⟨f, fun u v => ext.distinct u v trivial trivial, ⟨f, fun _ _ h => h.2⟩,
    ?_, fun u v d => ⟨specified u v d, ext.preserves u v trivial d⟩,
    fun u v w => ext.clique u v w trivial⟩
  intro u v
  constructor
  · intro uv
    have ne : u ≠ v := by
      intro eq
      subst u
      exact simple v uv
    have diff := ext.distinct u v trivial trivial ne
    by_cases lt : f u < f v
    · exact .inl ⟨uv, lt⟩
    exact .inr ⟨sym _ _ uv, by omega⟩
  · rintro (h | h)
    · exact h.1
    exact sym _ _ h.1

end

end OpenCausalScience.Papers.WangZhou2026.CliqueOrder
