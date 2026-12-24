import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CircleComponentOrientation

/-! A collider-free DAG skeleton admits any prescribed clique as an
initial block. The proof maintains the initial clique when removing a sink. -/

namespace CtfLean.PreferredCliqueOrientation

open BowDownward LatentProjection MaximalProjectionCompletion FiniteExogenous
open LEGRanking LEGMarkEquivalence CircleComponentOrientation DiscriminatingSectionPositions

variable {V : Type}

structure StrictOrder (V : Type) where
  before : Rel V
  irrefl : ∀ x, ¬ before x x
  trans : ∀ {x y z}, before x y → before y z → before x z
  total : ∀ {x y}, x ≠ y → before x y ∨ before y x

private noncomputable def groupedBefore (group : V → Prop) (inside outside : StrictOrder V) (x y : V) : Prop := by
  classical
  exact if group x then if group y then inside.before x y else True
    else if group y then False else outside.before x y

private noncomputable def groupOrder (group : V → Prop) (inside outside : StrictOrder V) : StrictOrder V where
  before := groupedBefore group inside outside
  irrefl := by
    intro x
    by_cases yes : group x
    · simpa [groupedBefore,yes] using inside.irrefl x
    · simpa [groupedBefore,yes] using outside.irrefl x
  trans := by
    intro x y z ab bc
    by_cases hx : group x <;> by_cases hy : group y <;> by_cases hz : group z <;>
      simp only [groupedBefore,hx,hy,hz,ite_true,ite_false] at ab bc ⊢
    all_goals first | contradiction | trivial | exact inside.trans ab bc | exact outside.trans ab bc
  total := by
    intro x y different
    by_cases hx : group x <;> by_cases hy : group y <;>
      simp only [groupedBefore,hx,hy,ite_true,ite_false]
    · exact inside.total different
    · exact .inl trivial
    · exact .inr trivial
    · exact outside.total different

private theorem group_precedes {group : V → Prop} {inside outside : StrictOrder V} {x y : V}
    (hx : group x) (hy : ¬ group y) : (groupOrder group inside outside).before x y := by
  simp [groupOrder,groupedBefore,hx,hy]

private theorem group_blocks {group : V → Prop} {inside outside : StrictOrder V} {x y : V}
    (hx : ¬ group x) (hy : group y) : ¬ (groupOrder group inside outside).before x y := by
  simp [groupOrder,groupedBefore,hx,hy]

private theorem group_inside {group : V → Prop} {inside outside : StrictOrder V} {x y : V}
    (hx : group x) (hy : group y) : (groupOrder group inside outside).before x y ↔ inside.before x y := by
  simp [groupOrder,groupedBefore,hx,hy]

private theorem group_outside {group : V → Prop} {inside outside : StrictOrder V} {x y : V}
    (hx : ¬ group x) (hy : ¬ group y) : (groupOrder group inside outside).before x y ↔ outside.before x y := by
  simp [groupOrder,groupedBefore,hx,hy]

private theorem flip_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun reverse =>
    reverse.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem no_adj_diagonal {g : Diagram V} (mag : BaseMAG g) (x : V) : ¬ GraphAdj g x x := by
  rintro (forward | reverse | pair)
  · exact mag.acyclic _ _ forward (.refl _)
  · exact mag.acyclic _ _ reverse (.refl _)
  · exact (mag.ancestral _ _ pair).1 (.refl _)

private theorem order_exists (finite : Enumerated V) : Nonempty (StrictOrder V) := by
  classical
  obtain ⟨nodes,enumerates⟩ := finite
  refine ⟨⟨fun x y => nodes.idxOf x < nodes.idxOf y, fun _ => Nat.lt_irrefl _, Nat.lt_trans, ?_⟩⟩
  intro x y different
  rcases Nat.lt_trichotomy (nodes.idxOf x) (nodes.idxOf y) with low | eq | high
  · exact .inl low
  · exact (different (index_unique (enumerates x) (enumerates y) eq)).elim
  · exact .inr high

private def CliqueIn (g : Diagram V) (nodes : List V) (clique : V → Prop) : Prop :=
  ∀ x y, x ∈ nodes → y ∈ nodes → clique x → clique y → x ≠ y → GraphAdj g x y

private def EarlierAreAdjacent (g : Diagram V) (nodes : List V) (order : StrictOrder V) : Prop :=
  ∀ x y z, x ∈ nodes → y ∈ nodes → z ∈ nodes → x ≠ z →
    GraphAdj g x y → GraphAdj g z y → order.before x y → order.before z y → GraphAdj g x z

private def BeforeOutside (nodes : List V) (clique : V → Prop) (order : StrictOrder V) : Prop :=
  ∀ x y, x ∈ nodes → y ∈ nodes → clique x → ¬ clique y → order.before x y

private theorem has_highest (rank : V → Nat) (nodes : List V) (notEmpty : nodes ≠ []) :
    ∃ last ∈ nodes, ∀ x ∈ nodes, rank x ≤ rank last := by
  induction nodes with
  | nil => exact (notEmpty rfl).elim
  | cons x rest ih =>
    by_cases empty : rest = []
    · subst rest
      exact ⟨x,List.mem_cons_self,fun y member => (List.mem_singleton.mp member).symm ▸ Nat.le_refl _⟩
    · obtain ⟨tailLast,member,maximal⟩ := ih empty
      by_cases early : rank x ≤ rank tailLast
      · exact ⟨tailLast,List.mem_cons_of_mem _ member,fun y seen =>
          (List.mem_cons.mp seen).elim (fun eq => eq ▸ early) (maximal y)⟩
      · exact ⟨x,List.mem_cons_self,fun y seen => (List.mem_cons.mp seen).elim
          (fun eq => eq ▸ Nat.le_refl _) (fun occurs =>
            Nat.le_trans (maximal y occurs) (Nat.le_of_lt (Nat.lt_of_not_ge early)))⟩

private theorem preferred_clique_order (g : Diagram V) (finite : Enumerated V) (mag : BaseMAG g)
    (pure : ∀ x y, ¬ g.bidirected x y) (colliderFree : ∀ x y z, ¬ UnshieldedCollider g x y z)
    (nodes : List V) (nodup : nodes.Nodup) (clique : V → Prop) (isClique : CliqueIn g nodes clique) :
    ∃ order : StrictOrder V, BeforeOutside nodes clique order ∧ EarlierAreAdjacent g nodes order := by
  classical
  obtain ⟨fallback⟩ := order_exists finite
  obtain ⟨rank,monotone⟩ := finite_acyclic_has_ranking finite g (fun _ _ edge => mag.acyclic _ _ edge)
  have all (n : Nat) : ∀ nodes : List V, nodes.length = n → nodes.Nodup → ∀ clique : V → Prop,
      CliqueIn g nodes clique →
        ∃ order : StrictOrder V, BeforeOutside nodes clique order ∧ EarlierAreAdjacent g nodes order := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro nodes size nodup clique isClique
      by_cases empty : nodes = []
      · subst nodes
        exact ⟨fallback, fun _ _ impossible => (List.not_mem_nil impossible).elim,
          fun _ _ _ impossible => (List.not_mem_nil impossible).elim⟩
      · obtain ⟨sink,memSink,highest⟩ := has_highest rank nodes empty
        let rest := nodes.erase sink
        have inRest (x : V) : x ∈ rest ↔ x ≠ sink ∧ x ∈ nodes := nodup.mem_erase_iff
        have shorter : rest.length < n := by
          have lengthRest : rest.length = nodes.length - 1 := List.length_erase_of_mem memSink
          have pos : 0 < nodes.length := List.length_pos_iff.mpr empty
          omega
        have dupFree : rest.Nodup := nodup.erase sink
        have neighborsClique : CliqueIn g nodes (fun x => GraphAdj g x sink) := by
          intro x y mx my ax ay diff
          have pointsIn {z : V} (here : z ∈ nodes) (adj : GraphAdj g z sink) : g.directed z sink := by
            rcases adj with direct | reverse | pair
            · exact direct
            · exact (Nat.not_lt_of_ge (highest z here) (monotone reverse)).elim
            · exact (pair.elim (pure _ _) (pure _ _)).elim
          apply Classical.byContradiction
          intro absent
          exact colliderFree x sink y ⟨diff,absent,.inl (pointsIn mx ax),.inl (pointsIn my ay)⟩
        by_cases selected : clique sink
        · let block := fun x => GraphAdj g x sink ∨ x = sink
          have blockClique : CliqueIn g nodes block := by
            intro x y mx my ax ay diff
            rcases ax with adjX | atX
            · rcases ay with adjY | atY
              · exact neighborsClique x y mx my adjX adjY diff
              · exact atY.symm ▸ adjX
            · rcases ay with adjY | atY
              · exact atX.symm ▸ flip_adj adjY
              · exact (diff (atX.trans atY.symm)).elim
          have preferredBlock (x : V) (mx : x ∈ nodes) (preferred : clique x) : block x := by
            by_cases same : x = sink
            · exact .inr same
            · exact .inl (isClique x sink mx memSink preferred selected same)
          obtain ⟨before,earlyNeighbors,colliders⟩ := ih rest.length shorter rest rfl dupFree
            (fun x => GraphAdj g x sink)
            (fun x y mx my => neighborsClique x y ((inRest x).mp mx).2 ((inRest y).mp my).2)
          let inside := groupOrder clique fallback fallback
          let order := groupOrder block inside before
          refine ⟨order,?_,?_⟩
          · intro x y mx _ preferred notPreferred
            have inBlock := preferredBlock x mx preferred
            by_cases yBlock : block y
            · exact (group_inside inBlock yBlock).mpr (group_precedes preferred notPreferred)
            · exact group_precedes inBlock yBlock
          · intro x y z mx my mz diff xy zy beforeXY beforeZY
            by_cases inBlock : block y
            · have insideX : block x := Classical.byContradiction (fun no =>
                group_blocks (inside := inside) (outside := before) no inBlock beforeXY)
              have insideZ : block z := Classical.byContradiction (fun no =>
                group_blocks (inside := inside) (outside := before) no inBlock beforeZY)
              exact blockClique x z mx mz insideX insideZ diff
            · have yNotSink : y ≠ sink := fun eq => inBlock (.inr eq)
              have xNotSink : x ≠ sink := by
                intro eq
                subst x
                exact inBlock (.inl (flip_adj xy))
              have zNotSink : z ≠ sink := by
                intro eq
                subst z
                exact inBlock (.inl (flip_adj zy))
              have yr := (inRest y).mpr ⟨yNotSink,my⟩
              have place {w : V} (wr : w ∈ rest) (neq : w ≠ sink) (ow : order.before w y) :
                  before.before w y := by
                by_cases wBlock : block w
                · exact earlyNeighbors w y wr yr (wBlock.resolve_right neq) (fun h => inBlock (.inl h))
                · exact (group_outside wBlock inBlock).mp ow
              have xr := (inRest x).mpr ⟨xNotSink,mx⟩
              have zr := (inRest z).mpr ⟨zNotSink,mz⟩
              exact colliders x y z xr yr zr diff xy zy (place xr xNotSink beforeXY) (place zr zNotSink beforeZY)
        · obtain ⟨before,earlyClique,colliders⟩ := ih rest.length shorter rest rfl dupFree clique
            (fun x y mx my => isClique x y ((inRest x).mp mx).2 ((inRest y).mp my).2)
          let order := groupOrder (fun x => x ≠ sink) before before
          refine ⟨order,?_,?_⟩
          · intro x y mx my preferred notPreferred
            have xNotSink : x ≠ sink := fun eq => selected (eq ▸ preferred)
            by_cases yNotSink : y ≠ sink
            · exact (group_inside (group := fun u : V => u ≠ sink) xNotSink yNotSink).mpr (earlyClique x y ((inRest x).mpr ⟨xNotSink,mx⟩)
                ((inRest y).mpr ⟨yNotSink,my⟩) preferred notPreferred)
            · exact group_precedes (group := fun u : V => u ≠ sink) xNotSink yNotSink
          · intro x y z mx my mz diff xy zy beforeXY beforeZY
            by_cases yNotSink : y ≠ sink
            · have xNotSink : x ≠ sink := Classical.byContradiction (fun no => group_blocks
                (group := fun u : V => u ≠ sink) (inside := before) (outside := before) no yNotSink beforeXY)
              have zNotSink : z ≠ sink := Classical.byContradiction (fun no => group_blocks
                (group := fun u : V => u ≠ sink) (inside := before) (outside := before) no yNotSink beforeZY)
              exact colliders x y z ((inRest x).mpr ⟨xNotSink,mx⟩) ((inRest y).mpr ⟨yNotSink,my⟩)
                ((inRest z).mpr ⟨zNotSink,mz⟩) diff xy zy
                ((group_inside (group := fun u : V => u ≠ sink) xNotSink yNotSink).mp beforeXY) ((group_inside (group := fun u : V => u ≠ sink) zNotSink yNotSink).mp beforeZY)
            · have eq : y = sink := Classical.byContradiction yNotSink
              exact neighborsClique x z mx mz (eq ▸ xy) (eq ▸ zy) diff
  exact all nodes.length nodes rfl nodup clique isClique

private theorem list_with_unique_members (nodes : List V) :
    ∃ unique : List V, unique.Nodup ∧ ∀ x, x ∈ nodes → x ∈ unique := by
  classical
  induction nodes with
  | nil => exact ⟨[],List.nodup_nil,fun _ impossible => impossible⟩
  | cons a rest ih =>
    obtain ⟨before,nodup,includes⟩ := ih
    by_cases known : a ∈ before
    · exact ⟨before,nodup,fun x membership => (List.mem_cons.mp membership).elim
        (fun eq => eq.symm ▸ known) (includes x)⟩
    · exact ⟨a :: before,List.nodup_cons.mpr ⟨known,nodup⟩,fun x membership =>
        (List.mem_cons.mp membership).elim
          (fun eq => List.mem_cons.mpr (.inl eq)) (fun later => List.mem_cons_of_mem _ (includes x later))⟩

private def orientBy (g : Diagram V) (order : StrictOrder V) : Diagram V :=
  ⟨fun x y => GraphAdj g x y ∧ order.before x y, fun _ _ => False⟩

theorem collider_free_orientation_with_designated_arrow (finite : Enumerated V) {g : Diagram V}
    (mag : BaseMAG g) (pure : ∀ x y, ¬ g.bidirected x y)
    (noCollider : ∀ x y z, ¬ UnshieldedCollider g x y z)
    {first next : V} (edge : GraphAdj g first next) :
    ∃ oriented : Diagram V, BaseMAG oriented ∧ (∀ x y, ¬ oriented.bidirected x y) ∧
      (∀ x y, GraphAdj g x y ↔ GraphAdj oriented x y) ∧
      (∀ x y z, ¬ UnshieldedCollider oriented x y z) ∧ oriented.directed first next := by
  classical
  obtain ⟨universeList,enumerates⟩ := finite
  obtain ⟨nodes,nodup,includes⟩ := list_with_unique_members universeList
  have all (x : V) : x ∈ nodes := includes x (enumerates x)
  obtain ⟨order,initial,cliqueParents⟩ := preferred_clique_order g ⟨universeList,enumerates⟩ mag pure noCollider
    nodes nodup (fun x => x = first) (fun _ _ _ _ a b different => (different (a.trans b.symm)).elim)
  let oriented := orientBy g order
  have skeleton (x y : V) : GraphAdj g x y ↔ GraphAdj oriented x y := by
    constructor
    · intro adj
      have different : x ≠ y := fun eq => no_adj_diagonal mag x (eq.symm ▸ adj)
      exact (order.total different).elim (fun prior => .inl ⟨adj,prior⟩)
        (fun later => .inr (.inl ⟨flip_adj adj,later⟩))
    · rintro (direct | reverse | twin)
      · exact direct.1
      · exact flip_adj reverse.1
      · exact (twin.elim id id).elim
  have acyclic : Acyclic oriented := by
    have expands {x y : V} (route : Ancestor oriented.directed x y) : x = y ∨ order.before x y := by
      induction route with
      | refl => exact .inl rfl
      | tail _ step ih => exact .inr (ih.elim (fun eq => eq.symm ▸ step.2) (fun prior => order.trans prior step.2))
    intro x y arrow returns
    exact order.irrefl x ((expands returns).elim (fun eq => eq ▸ arrow.2) (order.trans arrow.2))
  have spouseless : ∀ x y, ¬ oriented.bidirected x y := fun _ _ => id
  refine ⟨oriented,pure_acyclic_is_MAG spouseless acyclic,spouseless,skeleton,?_,edge,?_⟩
  · intro x y z collider
    rcases collider.2.2.1 with a | blocked
    · rcases collider.2.2.2 with b | blocked
      · exact collider.2.1 ((skeleton x z).mp
          (cliqueParents x y z (all x) (all y) (all z) collider.1 a.1 b.1 a.2 b.2))
      · exact blocked.elim id id
    · exact blocked.elim id id
  · exact initial first next (all first) (all next) rfl
      (fun eq => no_adj_diagonal mag first (eq ▸ edge))

#print axioms collider_free_orientation_with_designated_arrow

end CtfLean.PreferredCliqueOrientation
