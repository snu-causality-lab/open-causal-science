import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.SCMMarkTransfer
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.MActiveWalks
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous

/-! The edge selection in Zhang–Spirtes (2005), Theorem 1.
We work in the directed-to-bidirected direction of their proof. -/

namespace CtfLean.LEGMarkSelection

open BowDownward LatentProjection MaximalProjectionCompletion MSeparation MActiveWalks FiniteExogenous

variable {V : Type} {g h : Diagram V}

abbrev Ranking (g : Diagram V) (rank : V → Nat) := ∀ ⦃x y⦄, g.directed x y → rank x < rank y

def Difference (g h : Diagram V) (a b : V) : Prop :=
  g.directed a b ∧ ¬ h.directed a b

def DeleteArrow (g : Diagram V) (a b : V) : Rel V :=
  fun x y => g.directed x y ∧ ¬ (x = a ∧ y = b)

def markChanged (g : Diagram V) (a b : V) : Diagram V :=
  ⟨DeleteArrow g a b, fun x y => g.bidirected x y ∨ (x = a ∧ y = b)⟩

structure Selected (g h : Diagram V) (rank : V → Nat) (a b : V) : Prop where
  differs : Difference g h a b
  minHead : ∀ x y, Difference g h x y → rank b ≤ rank y
  maxTail : ∀ x, Difference g h x b → rank x ≤ rank a

private theorem best_of_list {A : Type} (le : A → A → Prop)
    (refl : ∀ x, le x x) (trans : ∀ {x y z}, le x y → le y z → le x z)
    (total : ∀ x y, le x y ∨ le y x)
    (P : A → Prop) (items : List A) :
    (∃ x, x ∈ items ∧ P x) →
      ∃ best, best ∈ items ∧ P best ∧ ∀ x, x ∈ items → P x → le best x := by
  classical
  induction items with
  | nil =>
    rintro ⟨_, member, _⟩
    exact (List.not_mem_nil member).elim
  | cons head rest ih =>
    intro someCandidate
    by_cases someRest : ∃ x, x ∈ rest ∧ P x
    · obtain ⟨best, inRest, good, minimal⟩ := ih someRest
      by_cases headGood : P head
      · rcases total head best with before | after
        · refine ⟨head, List.mem_cons_self, headGood, ?_⟩
          intro x member eligible
          rcases List.mem_cons.mp member with rfl | later
          · exact refl _
          · exact trans before (minimal x later eligible)
        · refine ⟨best, List.mem_cons_of_mem _ inRest, good, ?_⟩
          intro x member eligible
          rcases List.mem_cons.mp member with rfl | later
          · exact after
          · exact minimal x later eligible
      · refine ⟨best, List.mem_cons_of_mem _ inRest, good, ?_⟩
        intro x member eligible
        rcases List.mem_cons.mp member with rfl | later
        · exact (headGood eligible).elim
        · exact minimal x later eligible
    · obtain ⟨x, member, good⟩ := someCandidate
      rcases List.mem_cons.mp member with rfl | later
      · refine ⟨x, List.mem_cons_self, good, ?_⟩
        intro y member eligible
        rcases List.mem_cons.mp member with rfl | later
        · exact refl _
        · exact (someRest ⟨y, later, eligible⟩).elim
      · exact (someRest ⟨x, later, good⟩).elim

theorem choose_difference (finite : Enumerated V) (rank : V → Nat)
    (someDiff : ∃ x y, Difference g h x y) :
    ∃ a b, Selected g h rank a b := by
  obtain ⟨items, all⟩ := finite
  obtain ⟨x, y, diff⟩ := someDiff
  obtain ⟨b, _, ⟨z, zb⟩, minRank⟩ := best_of_list (fun x y => rank x ≤ rank y)
    (fun _ => Nat.le_refl _) (fun h₁ h₂ => Nat.le_trans h₁ h₂)
    (fun _ _ => Nat.le_total _ _) (fun b => ∃ a, Difference g h a b) items
    ⟨y, all y, x, diff⟩
  obtain ⟨a, _, ab, maxRank⟩ := best_of_list (fun x y => rank y ≤ rank x)
    (fun _ => Nat.le_refl _) (fun h₁ h₂ => Nat.le_trans h₂ h₁)
    (fun _ _ => Nat.le_total _ _) (fun a => Difference g h a b) items ⟨z, all z, zb⟩
  exact ⟨a, b, ab, fun x y diff => minRank y (all y) ⟨x, diff⟩,
    fun x diff => maxRank x (all x) diff⟩

theorem differing_arrow_becomes_spouse (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (loyal : Subrel h.directed g.directed) (gMAG : BaseMAG g)
    {a b : V} (diff : Difference g h a b) : Spouses h a b := by
  rcases (sameSkeleton a b).mp (Or.inl diff.1) with direct | reverse | spouses
  · exact (diff.2 direct).elim
  · exact (gMAG.acyclic a b diff.1 (.tail (.refl b) (loyal reverse))).elim
  · exact spouses

theorem preserve_spouse (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y)
    (loyal : Subrel h.directed g.directed) (gMAG : BaseMAG g)
    {a b : V} (spouses : Spouses g a b) : Spouses h a b := by
  rcases (sameSkeleton a b).mp (Or.inr (Or.inr spouses)) with direct | reverse | keeps
  · exact ((gMAG.ancestral a b spouses).1 (.tail (.refl a) (loyal direct))).elim
  · exact ((gMAG.ancestral a b spouses).2 (.tail (.refl b) (loyal reverse))).elim
  · exact keeps

theorem ancestor_le {edges : Rel V} {rank : V → Nat}
    (ranked : ∀ ⦃x y⦄, edges x y → rank x < rank y)
    {x y : V} (path : Ancestor edges x y) : rank x ≤ rank y := by
  induction path with
  | refl => exact Nat.le_refl _
  | tail _ edge ih => exact Nat.le_trans ih (Nat.le_of_lt (ranked edge))

theorem strict_ancestor_lt {edges : Rel V} {rank : V → Nat}
    (ranked : ∀ ⦃x y⦄, edges x y → rank x < rank y)
    {x y : V} (path : Ancestor edges x y) (distinct : x ≠ y) : rank x < rank y := by
  cases path with
  | refl => exact (distinct rfl).elim
  | tail before edge => exact Nat.lt_of_le_of_lt (ancestor_le ranked before) (ranked edge)

theorem ancestor_mono {r s : Rel V} (sub : Subrel r s)
    {x y : V} (path : Ancestor r x y) : Ancestor s x y := by
  induction path with
  | refl => exact .refl _
  | tail _ edge ih => exact .tail ih (sub edge)

private theorem missing_arrow {a b x y : V}
    (walk : Ancestor (DeleteArrow g a b) x y) :
    Ancestor h.directed x y ∨
      ∃ p q, Difference g h p q ∧ ¬ (p = a ∧ q = b) ∧
        Ancestor g.directed x p ∧ Ancestor g.directed q y := by
  classical
  induction walk with
  | refl => exact Or.inl (.refl _)
  | @tail p q previous edge ih =>
    rcases ih with retained | ⟨s, t, marked, other, before, after⟩
    · by_cases gone : h.directed p q
      · exact Or.inl (.tail retained gone)
      · exact Or.inr ⟨p, q, ⟨edge.1, gone⟩, edge.2,
          ancestor_mono (r := DeleteArrow g a b) (fun {_ _} step => step.1) previous, .refl _⟩
    · exact Or.inr ⟨s, t, marked, other, before, .tail after edge.1⟩

/-- Condition (t1) in Zhang–Spirtes Lemma 1 for their chosen edge. -/
theorem selected_arrow_has_no_alternate_path (gMAG : BaseMAG g) (hMAG : BaseMAG h)
    (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y) (loyal : Subrel h.directed g.directed)
    {rank : V → Nat} (ranked : Ranking g rank)
    {a b : V} (selected : Selected g h rank a b) :
    ¬ Ancestor (DeleteArrow g a b) a b := by
  intro walk
  rcases missing_arrow (h := h) walk with old | ⟨p, q, diff, different, before, after⟩
  · exact (hMAG.ancestral a b (differing_arrow_becomes_spouse sameSkeleton loyal gMAG selected.differs)).1 old
  · have sameHead : q = b := Classical.byContradiction fun neq =>
      Nat.not_le_of_gt (strict_ancestor_lt ranked after neq) (selected.minHead p q diff)
    subst q
    have sameTail : a = p := Classical.byContradiction fun neq =>
      Nat.not_le_of_gt (strict_ancestor_lt ranked before neq) (selected.maxTail p diff)
    exact different ⟨sameTail.symm, rfl⟩

theorem MarkovEquivalent.symm {g h : Diagram V} (equivalent : MarkovEquivalent g h) :
    MarkovEquivalent h g := fun s t Z distinct notS notT => (equivalent s t Z distinct notS notT).symm

theorem MarkovEquivalent.trans {g h j : Diagram V} (gh : MarkovEquivalent g h)
    (hj : MarkovEquivalent h j) : MarkovEquivalent g j :=
  fun s t Z distinct notS notT =>
    (gh s t Z distinct notS notT).trans (hj s t Z distinct notS notT)

private theorem graphAdj_distinct (mag : BaseMAG g) {x y : V} (edge : GraphAdj g x y) : x ≠ y := by
  rintro rfl
  rcases edge with fwd | rev | bidir
  · exact mag.acyclic _ _ fwd (.refl _)
  · exact mag.acyclic _ _ rev (.refl _)
  · exact (mag.ancestral _ _ bidir).1 (.refl _)

private theorem edge_connection (mag : BaseMAG g) {x y : V} (edge : GraphAdj g x y) (Z : V → Prop) :
    MConnected g Z x y := by
  apply (active_walk_iff_mconnected g Z x y (graphAdj_distinct mag edge)).mp
  rcases edge with fwd | rev | bidir
  · exact ⟨false, true, [], .edge (.inl ⟨rfl, rfl, fwd⟩)⟩
  · exact ⟨true, false, [], .edge (.inr (.inl ⟨rfl, rfl, rev⟩))⟩
  · exact ⟨true, true, [], .edge (.inr (.inr ⟨rfl, rfl, bidir⟩))⟩

theorem equivalent_same_skeleton (gMAG : BaseMAG g) (hMAG : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (x y : V) : GraphAdj g x y ↔ GraphAdj h x y := by
  have includes {old new : Diagram V} (oldMAG : BaseMAG old) (newMAG : BaseMAG new)
      (eqv : MarkovEquivalent old new) (edge : GraphAdj old x y) : GraphAdj new x y :=
    Classical.byContradiction fun missing =>
      baseMAG_ancestor_separator newMAG missing
        ((eqv x y (AncestorSeparator new x y) (graphAdj_distinct oldMAG edge)
          (fun h => h.2.1 rfl) (fun h => h.2.2 rfl)).mp (edge_connection oldMAG edge _))
  exact ⟨includes gMAG hMAG equivalent, includes hMAG gMAG (MarkovEquivalent.symm equivalent)⟩

private theorem active_collider_of_condition (g : Diagram V) (Z : V → Prop) {x : V}
    (member : Z x) : ActiveAt g Z x true true :=
  ⟨fun _ => ⟨x, member, .refl x⟩, fun impossible => (impossible ⟨rfl, rfl⟩).elim⟩

private theorem active_of_tail (g : Diagram V) (Z : V → Prop) {v : V} {p : Bool}
    (out : ¬ Z v) : ActiveAt g Z v p false :=
  ⟨fun impossible => ((by decide : false ≠ true) impossible.2).elim, fun _ => out⟩

private theorem no_new_unshielded_collider (gMAG : BaseMAG g) (equivalent : MarkovEquivalent g h)
    {x y z : V} (distinct : x ≠ z) (nonadjacent : ¬ GraphAdj g x z)
    {a b : Bool}
    (oldLeft : markedEdge g x a y true) (oldRight : g.directed y z)
    (newLeft : markedEdge h x b y true) (newRight : Spouses h y z) : False := by
  let Z := AncestorSeparator g x z
  have blocked := baseMAG_ancestor_separator gMAG nonadjacent
  have atY : Z y := Classical.byContradiction fun outside => blocked
    ((active_walk_iff_mconnected g Z x z distinct).mp
      ⟨a, true, [y], .prepend oldLeft (active_of_tail g Z outside)
        (.edge (.inl ⟨rfl, rfl, oldRight⟩))⟩)
  have active := (active_walk_iff_mconnected h Z x z distinct).mp
    ⟨b, true, [y], .prepend newLeft (active_collider_of_condition h Z atY)
      (.edge (.inr (.inr ⟨rfl, rfl, newRight⟩)))⟩
  exact blocked ((equivalent x z Z distinct (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)).mpr active)

structure ParentsAndSpouses (g : Diagram V) (a b : V) : Prop where
  parent : ∀ x, g.directed x a → g.directed x b
  spouse : ∀ x, Spouses g x a → g.directed x b ∨ Spouses g x b

/-- Both parent and spouse inclusions in (t2), proved by m-separation. -/
theorem selected_arrow_parent_and_spouse_inclusions (gMAG : BaseMAG g) (hMAG : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (loyal : Subrel h.directed g.directed)
    {rank : V → Nat} (ranked : Ranking g rank)
    {a b : V} (selected : Selected g h rank a b) : ParentsAndSpouses g a b := by
  classical
  have sameSkeleton := equivalent_same_skeleton gMAG hMAG equivalent
  have oldArrow := selected.differs.1
  have newSpouse := differing_arrow_becomes_spouse sameSkeleton loyal gMAG selected.differs
  have cannotReverseParent (x : V) (xa : g.directed x a) (bx : g.directed b x) : False :=
    gMAG.acyclic a b oldArrow (.tail (.tail (.refl b) bx) xa)
  have cannotReverseSpouse (x : V) (xa : Spouses g x a) (bx : g.directed b x) : False :=
    (gMAG.ancestral x a xa).2 (.tail (.tail (.refl a) oldArrow) bx)
  refine ⟨?_, ?_⟩
  · intro x xa
    have keep : h.directed x a := Classical.byContradiction fun lost =>
      Nat.not_le_of_gt (ranked oldArrow) (selected.minHead x a ⟨xa, lost⟩)
    have distinct : x ≠ b := by
      intro same
      subst x
      exact gMAG.acyclic a b oldArrow (.tail (.refl b) xa)
    have adjacent : GraphAdj g x b := Classical.byContradiction fun nonadjacent =>
      no_new_unshielded_collider gMAG equivalent distinct nonadjacent
        (.inl ⟨rfl, rfl, xa⟩) oldArrow (.inl ⟨rfl, rfl, keep⟩) newSpouse
    rcases adjacent with directs | reverse | spouses
    · exact directs
    · exact (cannotReverseParent x xa reverse).elim
    · exact ((gMAG.ancestral x b spouses).1 (.tail (.tail (.refl x) xa) oldArrow)).elim
  · intro x xa
    have distinct : x ≠ b := by
      intro same
      subst x
      exact (gMAG.ancestral b a xa).2 (.tail (.refl a) oldArrow)
    have keep := preserve_spouse sameSkeleton loyal gMAG xa
    have adjacent : GraphAdj g x b := Classical.byContradiction fun nonadjacent =>
      no_new_unshielded_collider gMAG equivalent distinct nonadjacent
        (.inr (.inr ⟨rfl, rfl, xa⟩)) oldArrow (.inr (.inr ⟨rfl, rfl, keep⟩)) newSpouse
    rcases adjacent with direct | reverse | spouses
    · exact Or.inl direct
    · exact (cannotReverseSpouse x xa reverse).elim
    · exact Or.inr spouses

def ParentCollider (g : Diagram V) (b : V) (x : V) (left right : Bool) : Prop :=
  left = true ∧ right = true ∧ g.directed x b

private theorem first_unconditioned_parent {Z : V → Prop} {d b a : V} {start ending : Bool}
    {inside : List V} (walk : MixedWalk g (ParentCollider g b) d start a ending inside)
    (unconditioned : ∃ x, x ∈ inside ∧ ¬ Z x) :
    ∃ p front, MixedWalk g (ActiveAt g Z) d start p true front ∧
      g.directed p b ∧ ¬ Z p := by
  classical
  induction walk with
  | edge _ =>
    obtain ⟨_, impossible, _⟩ := unconditioned
    exact (List.not_mem_nil impossible).elim
  | @prepend x y z _ incoming outgoing _ rest step turn next ih =>
    obtain ⟨rfl, rfl, parent⟩ := turn
    by_cases inZ : Z y
    · have badRest : ∃ p, p ∈ rest ∧ ¬ Z p := by
        obtain ⟨p, member, outZ⟩ := unconditioned
        rcases List.mem_cons.mp member with rfl | inRest
        · exact (outZ inZ).elim
        · exact ⟨p, inRest, outZ⟩
      obtain ⟨p, front, earlier, edge, outside⟩ := ih badRest
      exact ⟨p, y :: front, .prepend step (active_collider_of_condition g Z inZ) earlier,
        edge, outside⟩
    · exact ⟨y, [], .edge step, parent, inZ⟩

private theorem parents_conditioned {Z : V → Prop} {d b a : V} {start ending : Bool}
    {inside : List V} (walk : MixedWalk g (ParentCollider g b) d start a ending inside)
    (blocked : ¬ ActiveWalk g Z d b) (parent : g.directed a b) :
    Z a ∧ ∀ x ∈ inside, Z x := by
  classical
  have all : ∀ x ∈ inside, Z x := by
    intro x member
    apply Classical.byContradiction
    intro out
    obtain ⟨p, front, path, edge, outside⟩ := first_unconditioned_parent walk ⟨x, member, out⟩
    exact blocked ⟨start, true, front ++ [p],
      path.join (active_of_tail g Z outside) (.edge (.inl ⟨rfl, rfl, edge⟩))⟩
  refine ⟨Classical.byContradiction ?_, all⟩
  intro out
  have active : MixedWalk g (ActiveAt g Z) d start a ending inside := by
    apply walk.mapInterior
    intro x member i o turn
    obtain ⟨rfl, rfl, _⟩ := turn
    exact active_collider_of_condition g Z (all x member)
  exact blocked ⟨start, true, inside ++ [a],
    active.join (active_of_tail g Z out) (.edge (.inl ⟨rfl, rfl, parent⟩))⟩

private theorem markedEdge_keeps_heads (gMAG : BaseMAG g)
    (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y) (loyal : Subrel h.directed g.directed)
    {x y : V} {i o : Bool} (edge : markedEdge g x i y o) :
    ∃ j p, markedEdge h x j y p ∧ (i = true → j = true) ∧ (o = true → p = true) := by
  classical
  rcases edge with ⟨rfl, rfl, direct⟩ | ⟨rfl, rfl, reverse⟩ | ⟨rfl, rfl, spouse⟩
  · by_cases keep : h.directed x y
    · exact ⟨false, true, .inl ⟨rfl, rfl, keep⟩, id, id⟩
    · exact ⟨true, true, .inr (.inr ⟨rfl, rfl,
        differing_arrow_becomes_spouse sameSkeleton loyal gMAG ⟨direct, keep⟩⟩), fun _ => rfl, id⟩
  · by_cases keep : h.directed y x
    · exact ⟨true, false, .inr (.inl ⟨rfl, rfl, keep⟩), id, id⟩
    · have spouse := differing_arrow_becomes_spouse sameSkeleton loyal gMAG ⟨reverse, keep⟩
      exact ⟨true, true, .inr (.inr ⟨rfl, rfl, spouse.elim Or.inr Or.inl⟩), id, fun _ => rfl⟩
  · exact ⟨true, true, .inr (.inr ⟨rfl, rfl,
      preserve_spouse sameSkeleton loyal gMAG spouse⟩), id, id⟩

private theorem lift_parent_collider_walk (gMAG : BaseMAG g)
    (sameSkeleton : ∀ x y, GraphAdj g x y ↔ GraphAdj h x y) (loyal : Subrel h.directed g.directed)
    {Z : V → Prop} {d b a : V} {start ending : Bool}
    {inside : List V} (walk : MixedWalk g (ParentCollider g b) d start a ending inside)
    (all : ∀ x ∈ inside, Z x) :
    ∃ newStart newEnd, MixedWalk h (ActiveAt h Z) d newStart a newEnd inside ∧
      (start = true → newStart = true) ∧ (ending = true → newEnd = true) := by
  induction walk with
  | edge e =>
    obtain ⟨p, q, edge, first, second⟩ := markedEdge_keeps_heads gMAG sameSkeleton loyal e
    exact ⟨p, q, .edge edge, first, second⟩
  | @prepend x y z p incoming outgoing q tail e turn _ ih =>
    obtain ⟨rfl, rfl, _⟩ := turn
    obtain ⟨newStart, mid₁, edge, first, atY⟩ := markedEdge_keeps_heads gMAG sameSkeleton loyal e
    obtain ⟨mid₂, newEnd, suffix, atY', last⟩ := ih (fun w has => all w (List.mem_cons_of_mem _ has))
    have isTrue₁ := atY rfl
    have isTrue₂ := atY' rfl
    subst mid₁
    subst mid₂
    exact ⟨newStart, newEnd,
      .prepend edge (active_collider_of_condition h Z (all y List.mem_cons_self)) suffix, first, last⟩

private theorem marked_head_tail {x y : V} (edge : markedEdge g x true y false) : g.directed y x := by
  rcases edge with ⟨no, _⟩ | ⟨_, _, direction⟩ | ⟨_, no, _⟩
  · cases no
  · exact direction
  · cases no

private theorem parent_before_final_tail {d b a : V} {start : Bool} {inside : List V}
    (walk : MixedWalk g (ParentCollider g b) d start a false inside) (someParent : inside ≠ []) :
    ∃ x, g.directed a x ∧ g.directed x b := by
  generalize equal : false = final at walk
  induction walk with
  | edge _ => exact (someParent rfl).elim
  | @prepend x y z p incoming outgoing q rest mark turn suffix ih =>
    obtain ⟨_, rfl, yb⟩ := turn
    cases suffix with
    | edge last =>
      subst q
      exact ⟨y, marked_head_tail last, yb⟩
    | prepend _ _ _ =>
      exact ih (by simp) equal

/-- A discriminating path is represented by the nonempty collider-parent
prefix ending at `a`, followed by the fixed arrow `a → b`. A walk with that
structure is already enough for the obstruction. -/
def HasDiscriminatingPath (g : Diagram V) (a b : V) : Prop :=
  ∃ d start ending inside, d ≠ b ∧ ¬ GraphAdj g d b ∧ inside ≠ [] ∧
    MixedWalk g (ParentCollider g b) d start a ending inside

/-- Condition (t3) for the scheduled arrow, derived directly from an
ancestral separator in the source MAG. -/
theorem selected_arrow_has_no_discriminating_path (gMAG : BaseMAG g) (hMAG : BaseMAG h)
    (equivalent : MarkovEquivalent g h) (loyal : Subrel h.directed g.directed)
    {rank : V → Nat} (ranked : Ranking g rank)
    {a b : V} (selected : Selected g h rank a b) : ¬ HasDiscriminatingPath g a b := by
  intro path
  obtain ⟨d, start, ending, inside, distinct, nonadjacent, someParent, walk⟩ := path
  have sameSkeleton := equivalent_same_skeleton gMAG hMAG equivalent
  have endHead : ending = true := by
    cases ending with
    | true => rfl
    | false =>
      obtain ⟨x, ax, xb⟩ := parent_before_final_tail walk someParent
      have xNotB : x ≠ b := fun e => gMAG.acyclic x b xb
        (by cases e; exact .refl _)
      have xNotA : x ≠ a := fun e => gMAG.acyclic a x ax
        (by cases e; exact .refl _)
      have alternate : Ancestor (DeleteArrow g a b) a b :=
        .tail (.tail (.refl a) ⟨ax, fun eq => xNotB eq.2⟩) ⟨xb, fun eq => xNotA eq.1⟩
      exact (selected_arrow_has_no_alternate_path gMAG hMAG sameSkeleton loyal ranked selected alternate).elim
  subst ending
  let Z := AncestorSeparator g d b
  have blocks := baseMAG_ancestor_separator gMAG nonadjacent
  have blocksWalk : ¬ ActiveWalk g Z d b :=
    fun conn => blocks ((active_walk_iff_mconnected g Z d b distinct).mp conn)
  obtain ⟨atA, all⟩ := parents_conditioned walk blocksWalk selected.differs.1
  obtain ⟨newStart, newEnd, lifted, _, atEnd⟩ := lift_parent_collider_walk gMAG sameSkeleton loyal walk all
  have isHead := atEnd rfl
  subst newEnd
  have addedBidir := differing_arrow_becomes_spouse sameSkeleton loyal gMAG selected.differs
  have liftedWalk : ActiveWalk h Z d b :=
    ⟨newStart, true, inside ++ [a], lifted.join (active_collider_of_condition h Z atA)
      (.edge (.inr (.inr ⟨rfl, rfl, addedBidir⟩)))⟩
  have connected := (active_walk_iff_mconnected h Z d b distinct).mp liftedWalk
  exact blocks ((equivalent d b Z distinct (fun h => h.2.1 rfl)
    (fun h => h.2.2 rfl)).mpr connected)

#print axioms choose_difference
#print axioms selected_arrow_has_no_alternate_path
#print axioms equivalent_same_skeleton
#print axioms selected_arrow_parent_and_spouse_inclusions
#print axioms selected_arrow_has_no_discriminating_path

end CtfLean.LEGMarkSelection
