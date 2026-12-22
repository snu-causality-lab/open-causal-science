import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointParityLayouts
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.RestrictedBackdoorProjection

/-! Simple collider routes provide the ordered local ports of the parity model. -/

namespace NPAdjustment.JointParity

open CtfLean.BowDownward CtfLean.WorldTerms CtfLean.HiddenElimination
open NPAdjustment.FullDagRouting NPAdjustment.RestrictedBackdoorProjection

variable {V : Type}

inductive Linked (r : Rel V) : List V → Prop
  | one (v : V) : Linked r [v]
  | cons {x y : V} {rest : List V} : r x y → Linked r (y :: rest) → Linked r (x :: y :: rest)

theorem Linked.adjacent {r : Rel V} {sites : List V} (edges : Linked r sites) (i : Nat)
    (hi : i + 1 < sites.length) : r (sites[i]'(by omega)) sites[i + 1] := by
  induction edges generalizing i with
  | one _ => simp at hi
  | cons edge _ ih =>
    cases i with
    | zero => exact edge
    | succ i => exact ih i (by simpa using hi)

theorem Linked.snoc {r : Rel V} {x y : V} {rest : List V}
    (edges : Linked r (x :: rest)) (last : r ((x :: rest).getLast (by simp)) y) :
    Linked r (x :: (rest ++ [y])) := by
  induction rest generalizing x with
  | nil => exact .cons last (.one y)
  | cons x' tail ih =>
    cases edges with
    | cons edge inside =>
      exact .cons edge (ih inside (by simpa using last))

def Spouse (g : Diagram V) (x y : V) : Prop := g.bidirected x y ∨ g.bidirected y x

theorem head_head_spouse {g : Diagram V} {x y : V} (edge : markedEdge g x true y true) :
    Spouse g x y := by
  rcases edge with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, spouse⟩
  · cases h
  · cases h.symm
  · exact spouse

theorem tail_head_directed {g : Diagram V} {x y : V} (edge : markedEdge g x false y true) :
    g.directed x y := by
  rcases edge with ⟨_, _, arrow⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
  · exact arrow
  · cases h
  · cases h

theorem collider_path_sites_nodup {g : Diagram V} {ok : V → Prop} {x y : V}
    {inside : List V} {first last : Bool}
    (path : ColliderPath g ok x first y last inside) :
    (x :: inside ++ [y]).Nodup := by
  induction path with
  | single different _ => simp [different]
  | prepend xy xz xNotInside _ _ _ ih =>
    apply List.nodup_cons.mpr
    refine ⟨?_, ih⟩
    simp [xy, xz, xNotInside]

private theorem collider_spouse_list_aux {g : Diagram V} {ok : V → Prop} {x y : V}
    {inside : List V} {first last : Bool}
    (path : ColliderPath g ok x first y last inside) :
    first = true → last = true → Linked (Spouse g) (x :: inside ++ [y]) := by
  induction path with
  | single _ edge =>
    intro a b
    rw [a, b] at edge
    exact .cons (head_head_spouse edge) (.one _)
  | prepend _ _ _ edge _ _ ih =>
    intro a b
    rw [a] at edge
    exact .cons (head_head_spouse edge) (ih rfl b)

theorem collider_spouse_list {g : Diagram V} {ok : V → Prop} {x y : V} {inside : List V}
    (path : ColliderPath g ok x true y true inside) :
    Linked (Spouse g) (x :: inside ++ [y]) :=
  collider_spouse_list_aux path rfl rfl

/-- With a tail at the omitted endpoint, the first step is a parent arrow
and the remaining steps, if any, are hidden forks. -/
theorem collider_parent_list {g : Diagram V} {ok : V → Prop} {x y : V} {inside : List V}
    (path : ColliderPath g ok x false y true inside) :
    (inside = [] ∧ g.directed x y) ∨
      ∃ c rest, inside = c :: rest ∧ g.directed x c ∧ Linked (Spouse g) (c :: rest ++ [y]) := by
  cases path with
  | single _ edge => exact .inl ⟨rfl, tail_head_directed edge⟩
  | prepend _ _ _ edge _ path =>
    exact .inr ⟨_, _, rfl, tail_head_directed edge, collider_spouse_list path⟩

theorem ancestry_linked {edge : Rel V} {x y : V} (path : Ancestor edge x y) :
    ∃ suffix : List V, Linked edge (x :: suffix) ∧ (x :: suffix).getLast (by simp) = y := by
  induction path with
  | refl => exact ⟨[], .one _, rfl⟩
  | @tail u v route arrow ih =>
    obtain ⟨suffix, linked, last⟩ := ih
    have endEdge := last.symm ▸ arrow
    refine ⟨suffix ++ [v], linked.snoc endEdge, ?_⟩
    exact (List.getLast_append (l := x :: suffix) (l' := [v]) (by simp)).trans rfl

private theorem linked_rank_lt {edge : Rel V} (rank : V → Nat)
    (ranked : ∀ {a b}, edge a b → rank a < rank b)
    {sites : List V} (linked : Linked edge sites) (i j : Nat)
    (hi : i < sites.length) (hj : j < sites.length) (lt : i < j) :
    rank sites[i] < rank sites[j] := by
  induction j with
  | zero => omega
  | succ j ih =>
    have next := ranked (linked.adjacent j hj)
    by_cases same : i = j
    · subst i
      exact next
    · exact Nat.lt_trans (ih (by omega) (by omega)) next

theorem Linked.nodup_of_rank {edge : Rel V} (rank : V → Nat)
    (ranked : ∀ {a b}, edge a b → rank a < rank b) {sites : List V}
    (linked : Linked edge sites) : sites.Nodup := by
  change List.Pairwise (· ≠ ·) sites
  rw [List.pairwise_iff_getElem]
  intro i j hi hj lt equal
  exact (Nat.ne_of_lt (linked_rank_lt rank ranked linked i j hi hj lt)) (congrArg rank equal)

structure IndexedPath (edge : Rel V) (x y : V) where
  length : Nat
  site : Fin (length + 1) → V
  starts : site 0 = x
  ends : site (Fin.last length) = y
  simple : Function.Injective site
  links : ∀ i : Fin length, edge (site i.castSucc) (site i.succ)

theorem IndexedPath.ancestor_at {edge : Rel V} {x y : V}
    (path : IndexedPath edge x y) (i : Fin (path.length + 1)) :
    Ancestor edge x (path.site i) := by
  induction i using Fin.induction with
  | zero => rw [path.starts]; exact .refl _
  | succ i ih => exact .tail ih (path.links i)

def reportSites (x : V) (inside : List V) (i : Fin (inside.length + 1)) : V :=
  (x :: inside)[i.val]'i.isLt

theorem reportSites_simple {x : V} {inside : List V} (unique : (x :: inside).Nodup) :
    Function.Injective (reportSites x inside) := by
  intro i j same
  exact Fin.ext (unique.getElem_inj.mp same)

theorem reportSites_mem (x : V) (inside : List V) (i : Fin (inside.length + 1)) :
    reportSites x inside i ∈ x :: inside := List.getElem_mem i.isLt

def afterReport (x : V) (inside : List V) (w : V) (i : Fin (inside.length + 1)) : V :=
  ((x :: inside) ++ [w])[i.val + 1]'(by simp)

theorem report_afterReport_link {edge : Rel V} {x w : V} {inside : List V}
    (linked : Linked edge ((x :: inside) ++ [w])) (i : Fin (inside.length + 1)) :
    edge (reportSites x inside i) (afterReport x inside w i) := by
  have h : i.val + 1 < ((x :: inside) ++ [w]).length := by simp
  have he := linked.adjacent i.val h
  rw [List.getElem_append_left i.isLt] at he
  exact he

theorem afterReport_beforeEnd (x : V) (inside : List V) (w : V) (i : Fin inside.length) :
    afterReport x inside w i.castSucc = reportSites x inside i.succ := by
  unfold afterReport reportSites
  exact List.getElem_append_left (Nat.succ_lt_succ i.isLt)

theorem afterReport_end (x : V) (inside : List V) (w : V) :
    afterReport x inside w (Fin.last inside.length) = w := by
  unfold afterReport
  rw [List.getElem_append_right (by simp [Fin.last])]
  simp [Fin.last]

/-- A ranked directed arm from a causal vertex to the outcome supplies the
simple directed copy suffix. It may have length zero. -/
theorem ancestry_indexed {edge : Rel V} (rank : V → Nat)
    (ranked : ∀ {a b}, edge a b → rank a < rank b)
    {x y : V} (path : Ancestor edge x y) : Nonempty (IndexedPath edge x y) := by
  obtain ⟨suffix, linked, last⟩ := ancestry_linked path
  let site : Fin (suffix.length + 1) → V := fun i => (x :: suffix)[i.val]'i.isLt
  have nodup := linked.nodup_of_rank rank ranked
  refine ⟨⟨suffix.length, site, rfl, ?_, ?_, ?_⟩⟩
  · simpa [site, List.getLast_eq_getElem] using last
  · intro i j equal
    have e := (nodup.getElem_inj).mp equal
    exact Fin.ext e
  · intro i
    exact linked.adjacent i.val (Nat.succ_lt_succ i.isLt)

variable {Full Root : Type} {vis : Full → Prop} {g : Graph Full}

private theorem hiddenTail_route {x y : Full} (path : HiddenTail g.parent vis x y) :
    HiddenRoute g vis x y := by
  induction path with
  | here => exact .here _
  | prepend hidden edge _ ih => exact .prepend edge hidden ih

theorem projected_directed_port {x y : Obs vis}
    (edge : ProjDirected g.parent vis x.val y.val) : ObservedParent g vis x y := by
  obtain ⟨_, _, parent, edge, suffix⟩ := edge
  exact ⟨parent, hiddenTail_route suffix, edge⟩

/-- Give each edge of the selected bidirected path its own independent root
bit. Its two arms use the projections' actual hidden-fork witnesses. -/
def projected_fork_ports (left right : Root → Obs vis)
    (edge : ∀ i, ProjBidirected g.parent vis (left i).val (right i).val ∨
      ProjBidirected g.parent vis (right i).val (left i).val) :
    BidirectedWitnesses g vis Root where
  left := left
  right := right
  fork i := by
    rcases edge i with given | reversed
    · obtain ⟨_, _, _, apex, hidden, l, r⟩ := given
      exact ⟨apex, hidden, hiddenTail_route l, hiddenTail_route r⟩
    · obtain ⟨_, _, _, apex, hidden, r, l⟩ := reversed
      exact ⟨apex, hidden, hiddenTail_route l, hiddenTail_route r⟩

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.collider_path_sites_nodup
#print axioms NPAdjustment.JointParity.collider_spouse_list
#print axioms NPAdjustment.JointParity.collider_parent_list
#print axioms NPAdjustment.JointParity.ancestry_indexed
#print axioms NPAdjustment.JointParity.report_afterReport_link
#print axioms NPAdjustment.JointParity.afterReport_beforeEnd
#print axioms NPAdjustment.JointParity.afterReport_end
#print axioms NPAdjustment.JointParity.projected_fork_ports
