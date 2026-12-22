import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-!
# Elimination of hidden endogenous equations

Pointwise substitution step of PAG `prop:general-finite-representation`.
A ranked full SCM has separate primitive exogenous roots and typed parent
slots. The reduced mechanism stops at observed parent arguments and reads
only root slots accessible through hidden endogenous equations. The same
original root state is used for the full and reduced responses.
-/

namespace CtfLean.HiddenElimination

open WorldTerms FiniteExogenous

universe u v r s w k

variable {Full : Type u} {Value : Full → Type v} {Root : Type r}
variable {RootValue : Root → Type s} {graph : Graph Full}

abbrev RootState (RootValue : Root → Type s) := (root : Root) → RootValue root

/-- An equation has access to only the primitive roots assigned to it. -/
structure RootSCM (Value : Full → Type v) (RootValue : Root → Type s) (graph : Graph Full) where
  scope : Root → Full → Prop
  mechanism : (x : Full) → ((root : Subtype (fun i => scope i x)) → RootValue root.val) →
    ParentValues Value graph x → Value x

def RootSCM.toModel (scm : RootSCM Value RootValue graph) :
    Model Value (RootState RootValue) graph where
  mechanism x state := scm.mechanism x (fun root => state root.val)

/-- The directed suffix from a cursor to a target has no observed vertex
other than a possible observed target. It may have length zero. -/
inductive HiddenRoute (graph : Graph Full) (visible : Full → Prop) : Full → Full → Prop
  | here (target : Full) : HiddenRoute graph visible target target
  | prepend {p x target : Full} : graph.parent p x → ¬ visible p →
    HiddenRoute graph visible x target → HiddenRoute graph visible p target

theorem route_rank_le {visible : Full → Prop} {x target : Full}
    (path : HiddenRoute graph visible x target) : graph.rank x ≤ graph.rank target := by
  induction path with
  | here => exact Nat.le_refl _
  | prepend edge _ _ ih => exact Nat.le_trans (Nat.le_of_lt (graph.parentBefore edge)) ih

abbrev Observed (visible : Full → Prop) := Subtype visible
abbrev ObservedValue (Value : Full → Type v) (visible : Full → Prop) :=
  fun x : Observed visible => Value x.val

/-- Exactly the positive-length directed paths between observed variables
whose internal vertices are hidden. The last argument read while inlining
is the first edge of such a path. -/
def ObservedParent (graph : Graph Full) (visible : Full → Prop)
    (p x : Observed visible) : Prop :=
  ∃ cursor, HiddenRoute graph visible cursor x.val ∧ graph.parent p.val cursor

/-- An original root reaches an observed equation by an incidence into
that equation or into a chain of hidden endogenous equations. -/
def ProjectedRoot (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (root : Root) (x : Observed visible) : Prop :=
  ∃ cursor, HiddenRoute graph visible cursor x.val ∧ scm.scope root cursor

def observedGraph (graph : Graph Full) (visible : Full → Prop) : Graph (Observed visible) where
  parent := ObservedParent graph visible
  rank x := graph.rank x.val
  parentBefore := by
    rintro p x ⟨_, route, edge⟩
    exact Nat.lt_of_lt_of_le (graph.parentBefore edge) (route_rank_le route)

/-- Inline the equation at a cursor. A hidden parent is inlined recursively.
An observed parent is read from the target's projected parent slots. -/
noncomputable def inlineAt (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (target : Observed visible)
    (roots : (root : Root) → ProjectedRoot scm visible root target → RootValue root)
    (parents : ParentValues (ObservedValue Value visible) (observedGraph graph visible) target)
    (cursor : Full) (route : HiddenRoute graph visible cursor target.val) : Value cursor :=
  open scoped Classical in
  scm.mechanism cursor (fun root => roots root.val ⟨cursor, route, root.property⟩)
    (fun p edge =>
      if observed : visible p then parents ⟨p, observed⟩ ⟨cursor, route, edge⟩
      else inlineAt scm visible target roots parents p (.prepend edge observed route))
termination_by graph.rank cursor
decreasing_by exact graph.parentBefore edge

/-- The new mechanism's exogenous coordinate is limited to exactly the
reachable original root slots. It never reads other roots. -/
noncomputable def projectedLocalModel (scm : RootSCM Value RootValue graph) (visible : Full → Prop) :
    LocalModel (ObservedValue Value visible) (RootState RootValue) (observedGraph graph visible) where
  Local x := (root : Subtype (fun i => ProjectedRoot scm visible i x)) → RootValue root.val
  project _ state root := state root.val
  mechanism x rootSlots parents :=
    inlineAt scm visible x (fun root proof => rootSlots ⟨root, proof⟩) parents x.val (.here x.val)

/-- Extend a hard intervention by leaving every hidden variable alone. -/
noncomputable def liftHard (visible : Full → Prop)
    (hard : HardIntervention (ObservedValue Value visible)) : HardIntervention Value :=
  open scoped Classical in
  fun x => if observed : visible x then hard ⟨x, observed⟩ else none

theorem liftHard_observed (visible : Full → Prop)
    (hard : HardIntervention (ObservedValue Value visible)) (x : Observed visible) :
    liftHard visible hard x.val = hard x := by
  unfold liftHard
  rw [dite_eq_left x.property]

theorem liftHard_hidden (visible : Full → Prop)
    (hard : HardIntervention (ObservedValue Value visible)) {x : Full} (hidden : ¬ visible x) :
    liftHard visible hard x = none := by
  unfold liftHard
  rw [dite_eq_right hidden]

/-- An unclamped inlined equation matches the full response when it is fed
the full observed values of its projected parent arguments. -/
theorem inlineAt_eq_full (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (state : RootState RootValue) (hard : HardIntervention (ObservedValue Value visible))
    (target : Observed visible) (cursor : Full)
    (route : HiddenRoute graph visible cursor target.val)
    (unclamped : liftHard visible hard cursor = none) :
    inlineAt scm visible target (fun root _ => state root)
      (fun p _ => runHard scm.toModel state (liftHard visible hard) p.val) cursor route =
    runHard scm.toModel state (liftHard visible hard) cursor := by
  revert route unclamped
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction (C := fun current =>
    ∀ (route : HiddenRoute graph visible current target.val), liftHard visible hard current = none →
      inlineAt scm visible target (fun root _ => state root)
        (fun p _ => runHard scm.toModel state (liftHard visible hard) p.val) current route =
      runHard scm.toModel state (liftHard visible hard) current) cursor ?_
  intro current ih route unclamped
  rw [inlineAt.eq_def, runHard.eq_def scm.toModel state (liftHard visible hard) current, unclamped]
  simp only [RootSCM.toModel]
  apply congrArg (scm.mechanism current (fun root => state root.val))
  funext p edge
  split
  · rfl
  · rename_i hidden
    exact ih p (graph.parentBefore edge) (.prepend edge hidden route)
      (liftHard_hidden visible hard hidden)

/-- At each original exogenous state, every observed hard response is
preserved, for every observed intervention and every observed variable. -/
theorem observed_hard_preserved (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (state : RootState RootValue) (hard : HardIntervention (ObservedValue Value visible))
    (x : Observed visible) :
    runHard (projectedLocalModel scm visible).toModel state hard x =
      runHard scm.toModel state (liftHard visible hard) x.val := by
  refine (InvImage.wf (observedGraph graph visible).rank Nat.lt_wfRel.wf).induction (C := fun y =>
    runHard (projectedLocalModel scm visible).toModel state hard y =
      runHard scm.toModel state (liftHard visible hard) y.val) x ?_
  intro x ih
  cases intervened : hard x with
  | some result =>
    rw [runHard.eq_def (projectedLocalModel scm visible).toModel state hard x,
      runHard.eq_def scm.toModel state (liftHard visible hard) x.val,
      liftHard_observed, intervened]
  | none =>
    rw [runHard.eq_def (projectedLocalModel scm visible).toModel state hard x, intervened]
    change inlineAt scm visible x (fun root _ => state root)
      (fun p _ => runHard (projectedLocalModel scm visible).toModel state hard p) x.val (.here x.val) =
      runHard scm.toModel state (liftHard visible hard) x.val
    have parentEq : (fun (p : Observed visible) (_ : (observedGraph graph visible).parent p x) =>
        runHard (projectedLocalModel scm visible).toModel state hard p) =
        fun (p : Observed visible) (_ : (observedGraph graph visible).parent p x) =>
          runHard scm.toModel state (liftHard visible hard) p.val := by
      funext p edge
      exact ih p ((observedGraph graph visible).parentBefore edge)
    rw [parentEq]
    exact inlineAt_eq_full scm visible state hard x x.val (.here x.val)
      ((liftHard_observed visible hard x).trans intervened)

/-- Full-model observed evaluator at a hard intervention. -/
noncomputable def evalFullObservedHard (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (state : RootState RootValue) (hard : HardIntervention (ObservedValue Value visible)) :
    Valuation (ObservedValue Value visible) :=
  fun x => runHard scm.toModel state (liftHard visible hard) x.val

theorem observed_nested_preserved (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (state : RootState RootValue) {n : Nat} (plan : WorldPlan (ObservedValue Value visible) n) :
    ∀ world x,
      runWorld (runHard (projectedLocalModel scm visible).toModel state) plan world x =
      runWorld (evalFullObservedHard scm visible state) plan world x :=
  hard_response_agreement_implies_world_agreement _ _
    (observed_hard_preserved scm visible state) plan

theorem observed_conjunction_preserved (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (state : RootState RootValue) {n : Nat} (plan : WorldPlan (ObservedValue Value visible) n)
    (atoms : List (WorldAtom (ObservedValue Value visible) n)) :
    worldEventHolds (runWorld (runHard (projectedLocalModel scm visible).toModel state) plan) atoms ↔
      worldEventHolds (runWorld (evalFullObservedHard scm visible state) plan) atoms :=
  hard_response_agreement_implies_event_agreement _ _
    (observed_hard_preserved scm visible state) plan atoms

theorem observed_conjunction_mass_preserved {Weight : Type w}
    (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (mass : EventMass (RootState RootValue) Weight)
    {n : Nat} (plan : WorldPlan (ObservedValue Value visible) n)
    (atoms : List (WorldAtom (ObservedValue Value visible) n)) :
    mass (fun state =>
      worldEventHolds (runWorld (runHard (projectedLocalModel scm visible).toModel state) plan) atoms) =
    mass (fun state =>
      worldEventHolds (runWorld (evalFullObservedHard scm visible state) plan) atoms) := by
  apply congrArg mass
  funext state
  exact propext (observed_conjunction_preserved scm visible state plan atoms)

/-- Promote the original primitive roots to vertices, never to targets of arrows. -/
def promotedGraph (scm : RootSCM Value RootValue graph) : Graph (Sum Full Root) where
  parent
    | .inl x, .inl y => graph.parent x y
    | .inr root, .inl y => scm.scope root y
    | _, .inr _ => False
  rank
    | .inl x => graph.rank x + 1
    | .inr _ => 0
  parentBefore := by
    intro p x edge
    cases p <;> cases x
    · exact Nat.succ_lt_succ (graph.parentBefore edge)
    · exact edge.elim
    · exact Nat.zero_lt_succ _
    · exact edge.elim

def promotedVisible (visible : Full → Prop) : Sum Full Root → Prop
  | .inl x => visible x
  | .inr _ => False

private theorem promote_endogenous_route (scm : RootSCM Value RootValue graph)
    {visible : Full → Prop} {x y : Full} (path : HiddenRoute graph visible x y) :
    HiddenRoute (promotedGraph scm) (promotedVisible visible) (.inl x) (.inl y) := by
  induction path with
  | here => exact .here _
  | @prepend p x target edge hidden _ ih =>
    exact .prepend (x := .inl x)
      (show (promotedGraph scm).parent (.inl p) (.inl x) from edge) hidden ih

private theorem classify_promoted_route (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) {start finish : Sum Full Root}
    (path : HiddenRoute (promotedGraph scm) (promotedVisible visible) start finish) :
    ∀ target, finish = .inl target →
    match start with
    | .inl cursor => HiddenRoute graph visible cursor target
    | .inr root => ∃ cursor, HiddenRoute graph visible cursor target ∧ scm.scope root cursor := by
  induction path with
  | here x =>
    intro target equal
    subst x
    exact .here target
  | @prepend p x finish edge hidden _ ih =>
    intro target equal
    specialize ih target equal
    cases p <;> cases x
    · exact .prepend edge hidden ih
    · exact edge.elim
    · exact ⟨_, ih, edge⟩
    · exact edge.elim

/-- The syntactic root slots of a substituted equation are precisely the
primitive roots with a directed path to it through only hidden vertices. -/
theorem projected_root_iff_promoted_route (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (root : Root) (target : Observed visible) :
    ProjectedRoot scm visible root target ↔
      HiddenRoute (promotedGraph scm) (promotedVisible visible) (.inr root) (.inl target.val) := by
  constructor
  · rintro ⟨cursor, suffix, scope⟩
    exact .prepend (x := .inl cursor)
      (show (promotedGraph scm).parent (.inr root) (.inl cursor) from scope)
      (fun h => h) (promote_endogenous_route scm suffix)
  · intro path
    exact classify_promoted_route scm visible path target.val rfl

/-- A two-arm hidden fork in the promoted DAG. The arms may share a hidden
prefix. Its use here records a latent common-ancestor path witness. -/
def HiddenFork (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (left right : Observed visible) : Prop :=
  left ≠ right ∧
    ∃ common : Sum Full Root, ¬ promotedVisible visible common ∧
      HiddenRoute (promotedGraph scm) (promotedVisible visible) common (.inl left.val) ∧
      HiddenRoute (promotedGraph scm) (promotedVisible visible) common (.inl right.val)

theorem shared_root_gives_hidden_fork (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (root : Root) {left right : Observed visible} (different : left ≠ right)
    (leftScope : ProjectedRoot scm visible root left)
    (rightScope : ProjectedRoot scm visible root right) : HiddenFork scm visible left right :=
  ⟨different, .inr root, (fun h => h),
    (projected_root_iff_promoted_route scm visible root left).mp leftScope,
    (projected_root_iff_promoted_route scm visible root right).mp rightScope⟩

/-- An explicit directed arm of a fork. The list omits the start and
contains the endpoint if the arm has positive length. -/
inductive HiddenArm (graph : Graph Full) (visible : Full → Prop) :
    Full → Full → List Full → Prop
  | here (x : Full) : HiddenArm graph visible x x []
  | prepend {p x target : Full} {rest : List Full} : graph.parent p x → ¬ visible p →
    HiddenArm graph visible x target rest → HiddenArm graph visible p target (x :: rest)

theorem HiddenArm.route {visible : Full → Prop} {x z : Full} {arm : List Full}
    (path : HiddenArm graph visible x z arm) : HiddenRoute graph visible x z := by
  induction path with
  | here => exact .here _
  | prepend edge hidden _ ih => exact .prepend edge hidden ih

private theorem route_has_arm {visible : Full → Prop} {x z : Full}
    (path : HiddenRoute graph visible x z) :
    ∃ arm, HiddenArm graph visible x z arm := by
  induction path with
  | here => exact ⟨[], .here _⟩
  | prepend edge hidden _ ih =>
    obtain ⟨arm, marked⟩ := ih
    exact ⟨_ :: arm, .prepend edge hidden marked⟩

private theorem arm_member_rank_route {visible : Full → Prop} {x z : Full} {arm : List Full}
    (path : HiddenArm graph visible x z arm) (node : Full) (mem : node ∈ arm) :
    graph.rank x < graph.rank node ∧ HiddenRoute graph visible node z := by
  induction path with
  | here => exact (List.not_mem_nil mem).elim
  | prepend edge _ rest ih =>
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨graph.parentBefore edge, rest.route⟩
    · have deeper := ih later
      exact ⟨Nat.lt_trans (graph.parentBefore edge) deeper.1, deeper.2⟩

theorem HiddenArm.simple {visible : Full → Prop} {x z : Full} {arm : List Full}
    (path : HiddenArm graph visible x z arm) : (x :: arm).Nodup := by
  induction path with
  | here => simp
  | prepend edge hidden rest ih =>
    refine List.nodup_cons.mpr ⟨?_, ih⟩
    intro occurs
    exact Nat.lt_irrefl _ (arm_member_rank_route (.prepend edge hidden rest) _ occurs).1

private theorem visible_start_eq_end {visible : Full → Prop} {x z : Full}
    (path : HiddenRoute graph visible x z) (seen : visible x) : x = z := by
  cases path with
  | here => rfl
  | prepend _ hidden _ => exact (hidden seen).elim

private theorem deepest_of_bounded_rank {Node : Type u} (rank : Node → Nat) (eligible : Node → Prop)
    (nonempty : ∃ node, eligible node) (bound : Nat)
    (bounded : ∀ node, eligible node → rank node ≤ bound) :
    ∃ node, eligible node ∧ ∀ other, eligible other → rank other ≤ rank node := by
  induction bound with
  | zero =>
    obtain ⟨node, valid⟩ := nonempty
    exact ⟨node, valid, fun other eligibleOther =>
      Nat.le_trans (bounded other eligibleOther) (Nat.zero_le _)⟩
  | succ bound ih =>
    classical
    by_cases solved : ∃ node, eligible node ∧ rank node = bound + 1
    · obtain ⟨node, valid, maximum⟩ := solved
      exact ⟨node, valid, fun other eligibleOther => maximum ▸ bounded other eligibleOther⟩
    · apply ih
      intro node valid
      have below := bounded node valid
      have different : rank node ≠ bound + 1 := fun equal => solved ⟨node, valid, equal⟩
      exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne below different)

/-- Latent-only bidirected trek, expressed by simple directed arms that
meet only at their common hidden start. -/
def SimpleHiddenFork (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (left right : Observed visible) : Prop :=
  left ≠ right ∧
    ∃ (common : Sum Full Root) (leftArm rightArm : List (Sum Full Root)),
      ¬ promotedVisible visible common ∧
      HiddenArm (promotedGraph scm) (promotedVisible visible) common (.inl left.val) leftArm ∧
      HiddenArm (promotedGraph scm) (promotedVisible visible) common (.inl right.val) rightArm ∧
      ∀ node ∈ leftArm, node ∉ rightArm

/-- Any hidden common ancestor produces a simple latent-only trek. Choose
a common ancestor of greatest rank so its arms cannot meet further down. -/
theorem simple_fork_of_hidden_fork (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) {left right : Observed visible}
    (fork : HiddenFork scm visible left right) : SimpleHiddenFork scm visible left right := by
  let dag := promotedGraph scm
  let seen := promotedVisible (Root := Root) visible
  let eligible (node : Sum Full Root) :=
    ¬ seen node ∧ HiddenRoute dag seen node (.inl left.val) ∧ HiddenRoute dag seen node (.inl right.val)
  obtain ⟨distinct, nonempty⟩ := fork
  obtain ⟨common, ⟨hidden, toLeft, toRight⟩, deepest⟩ :=
    deepest_of_bounded_rank dag.rank eligible nonempty (dag.rank (.inl left.val))
      (fun _ valid => route_rank_le valid.2.1)
  obtain ⟨leftArm, lPath⟩ := route_has_arm toLeft
  obtain ⟨rightArm, rPath⟩ := route_has_arm toRight
  refine ⟨distinct, common, leftArm, rightArm, hidden, lPath, rPath, ?_⟩
  intro node inLeft inRight
  obtain ⟨greater, reachesLeft⟩ := arm_member_rank_route lPath node inLeft
  have reachesRight := (arm_member_rank_route rPath node inRight).2
  have notSeen : ¬ seen node := by
    intro observed
    have same : (Sum.inl left.val : Sum Full Root) = .inl right.val :=
      (visible_start_eq_end reachesLeft observed).symm.trans
        (visible_start_eq_end reachesRight observed)
    exact distinct (Subtype.ext (Sum.inl.inj same))
  exact Nat.not_lt_of_ge (deepest node ⟨notSeen, reachesLeft, reachesRight⟩) greater

/-- Every pair in one primitive root's observed scope forms a bidirected
trek in the promoted DAG, with no repeated hidden interior vertex. -/
theorem shared_root_gives_simple_fork (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (root : Root) {left right : Observed visible} (different : left ≠ right)
    (leftScope : ProjectedRoot scm visible root left)
    (rightScope : ProjectedRoot scm visible root right) : SimpleHiddenFork scm visible left right :=
  simple_fork_of_hidden_fork scm visible
    (shared_root_gives_hidden_fork scm visible root different leftScope rightScope)

section Grouping

variable {Group : Type k}

abbrev GroupedSlots (RootValue : Root → Type s) (group : Root → Group) (key : Group) :=
  (root : Subtype (fun i => group i = key)) → RootValue root.val

abbrev GroupedState (RootValue : Root → Type s) (group : Root → Group) :=
  (key : Group) → GroupedSlots RootValue group key

/-- Collect the original roots into disjoint vector slots indexed by groups. -/
def groupState (group : Root → Group) (state : RootState RootValue) : GroupedState RootValue group :=
  fun _ root => state root.val

/-- The assigned group contains every observed variable reached by that
root. An observed graph may add parent slots, which the equation ignores. -/
noncomputable def groupedLocalModel (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (group : Root → Group) (serves : Group → Observed visible → Prop)
    (covered : ∀ root x, ProjectedRoot scm visible root x → serves (group root) x)
    (extended : Graph (Observed visible))
    (includes : ∀ p x, ObservedParent graph visible p x → extended.parent p x) :
    LocalModel (ObservedValue Value visible) (GroupedState RootValue group) extended where
  Local x := (key : Subtype (fun key => serves key x)) → GroupedSlots RootValue group key.val
  project _ grouped key := grouped key.val
  mechanism x groups parents :=
    inlineAt scm visible x
      (fun root reach => groups ⟨group root, covered root x reach⟩ ⟨root, rfl⟩)
      (fun p edge => parents p (includes p x edge)) x.val (.here x.val)

/-- The grouped representation, even on a directed supergraph, agrees with
the inlined observed model under every hard intervention. -/
theorem grouped_hard_eq_projected (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (group : Root → Group) (serves : Group → Observed visible → Prop)
    (covered : ∀ root x, ProjectedRoot scm visible root x → serves (group root) x)
    (extended : Graph (Observed visible))
    (includes : ∀ p x, ObservedParent graph visible p x → extended.parent p x)
    (state : RootState RootValue) (hard : HardIntervention (ObservedValue Value visible))
    (x : Observed visible) :
    runHard (groupedLocalModel scm visible group serves covered extended includes).toModel
      (groupState group state) hard x =
    runHard (projectedLocalModel scm visible).toModel state hard x := by
  let grouped := (groupedLocalModel scm visible group serves covered extended includes).toModel
  let projected := (projectedLocalModel scm visible).toModel
  change runHard grouped (groupState group state) hard x = runHard projected state hard x
  refine (InvImage.wf (observedGraph graph visible).rank Nat.lt_wfRel.wf).induction
    (C := fun y => runHard grouped (groupState group state) hard y =
      runHard projected state hard y) x ?_
  intro x ih
  rw [runHard.eq_def grouped (groupState group state) hard x,
    runHard.eq_def projected state hard x]
  cases hard x
  · have parentEq : (fun (p : Observed visible) (_ : ObservedParent graph visible p x) =>
        runHard grouped (groupState group state) hard p) =
        fun (p : Observed visible) (_ : ObservedParent graph visible p x) =>
          runHard projected state hard p := by
      funext p edge
      exact ih p ((observedGraph graph visible).parentBefore edge)
    change inlineAt scm visible x (fun root _ => state root)
        (fun p _ => runHard grouped (groupState group state) hard p) x.val (.here x.val) =
      inlineAt scm visible x (fun root _ => state root)
        (fun p _ => runHard projected state hard p) x.val (.here x.val)
    exact congrArg (fun parents => inlineAt scm visible x (fun root _ => state root)
      parents x.val (.here x.val)) parentEq
  · rfl

theorem grouped_hard_eq_full (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (group : Root → Group) (serves : Group → Observed visible → Prop)
    (covered : ∀ root x, ProjectedRoot scm visible root x → serves (group root) x)
    (extended : Graph (Observed visible))
    (includes : ∀ p x, ObservedParent graph visible p x → extended.parent p x)
    (state : RootState RootValue) (hard : HardIntervention (ObservedValue Value visible))
    (x : Observed visible) :
    runHard (groupedLocalModel scm visible group serves covered extended includes).toModel
      (groupState group state) hard x =
    runHard scm.toModel state (liftHard visible hard) x.val :=
  (grouped_hard_eq_projected scm visible group serves covered extended includes state hard x).trans
    (observed_hard_preserved scm visible state hard x)

theorem grouped_observed_event_preserved (scm : RootSCM Value RootValue graph)
    (visible : Full → Prop) (group : Root → Group) (serves : Group → Observed visible → Prop)
    (covered : ∀ root x, ProjectedRoot scm visible root x → serves (group root) x)
    (extended : Graph (Observed visible))
    (includes : ∀ p x, ObservedParent graph visible p x → extended.parent p x)
    (state : RootState RootValue) {n : Nat} (plan : WorldPlan (ObservedValue Value visible) n)
    (atoms : List (WorldAtom (ObservedValue Value visible) n)) :
    worldEventHolds (runWorld (runHard
      (groupedLocalModel scm visible group serves covered extended includes).toModel
      (groupState group state)) plan) atoms ↔
      worldEventHolds (runWorld (evalFullObservedHard scm visible state) plan) atoms :=
  hard_response_agreement_implies_event_agreement _ _
    (grouped_hard_eq_full scm visible group serves covered extended includes state) plan atoms

theorem grouped_observed_event_mass_preserved {Weight : Type w}
    (scm : RootSCM Value RootValue graph) (visible : Full → Prop)
    (group : Root → Group) (serves : Group → Observed visible → Prop)
    (covered : ∀ root x, ProjectedRoot scm visible root x → serves (group root) x)
    (extended : Graph (Observed visible))
    (includes : ∀ p x, ObservedParent graph visible p x → extended.parent p x)
    (mass : EventMass (RootState RootValue) Weight)
    {n : Nat} (plan : WorldPlan (ObservedValue Value visible) n)
    (atoms : List (WorldAtom (ObservedValue Value visible) n)) :
    pushforward mass (groupState group) (fun grouped =>
      worldEventHolds (runWorld (runHard
        (groupedLocalModel scm visible group serves covered extended includes).toModel grouped) plan)
        atoms) =
    mass (fun state =>
      worldEventHolds (runWorld (evalFullObservedHard scm visible state) plan) atoms) := by
  unfold pushforward
  apply congrArg mass
  funext state
  exact propext (grouped_observed_event_preserved scm visible group serves covered extended
    includes state plan atoms)

/-- Independence of disjoint original root blocks implies independence
of disjoint collections of grouped vector roots. -/
theorem grouped_root_blocks_independent {Weight : Type w} [Mul Weight]
    (group : Root → Group) (mass : EventMass (RootState RootValue) Weight)
    (independent : ∀ left right : Root → Prop, (∀ root, left root → ¬ right root) →
      Independent mass (restrictBlock left) (restrictBlock right))
    (left right : Group → Prop) (disjoint : ∀ key, left key → ¬ right key) :
    Independent (pushforward mass (groupState group)) (restrictBlock left) (restrictBlock right) := by
  let preimage (side : Group → Prop) (root : Root) := side (group root)
  let gather (side : Group → Prop)
      (roots : (root : Subtype (preimage side)) → RootValue root.val)
      (key : Subtype side) (root : Subtype (fun i => group i = key.val)) : RootValue root.val :=
    roots ⟨root.val, show side (group root.val) from by rw [root.property]; exact key.property⟩
  exact (independent (preimage left) (preimage right) (fun root => disjoint (group root))).map
    (gather left) (gather right)

end Grouping

#print axioms route_rank_le
#print axioms inlineAt_eq_full
#print axioms observed_hard_preserved
#print axioms observed_nested_preserved
#print axioms observed_conjunction_mass_preserved
#print axioms projected_root_iff_promoted_route
#print axioms shared_root_gives_hidden_fork
#print axioms shared_root_gives_simple_fork
#print axioms grouped_hard_eq_full
#print axioms grouped_observed_event_mass_preserved
#print axioms grouped_root_blocks_independent

end CtfLean.HiddenElimination
