import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedCircleOrientation

/-! Shortest bad routes in a completion of recorded orientation marks. -/

namespace CtfLean.RecordedCompletionAncestry

open BowDownward LatentProjection MSeparation MaximalProjectionCompletion FiniteExogenous
open LEGMarkSelection LEGMarkEquivalence ShortestDirectedRoutes LoyalCompletionAncestry
open OrientationRuleRun OrientationRuleSaturation SaturatedMarkDiscrimination
open RecordedHeadBalance RecordedCircleCompletion

variable {V : Type} {base circles : Diagram V} {marks : Marks V}

local notation "G" => completeRecorded base marks circles

private theorem flip_adj {g : Diagram V} {x y : V} (edge : GraphAdj g x y) : GraphAdj g y x :=
  edge.elim (fun direct => .inr (.inl direct)) fun r =>
    r.elim Or.inl (fun pair => .inr (.inr (pair.elim Or.inr Or.inl)))

private theorem separate (mag : BaseMAG base) {x y : V} (edge : GraphAdj base x y) : x ≠ y := by
  intro eq
  subst y
  rcases edge with arrow | reverse | pair
  · exact mag.acyclic _ _ arrow (.refl _)
  · exact mag.acyclic _ _ reverse (.refl _)
  · exact (mag.ancestral _ _ pair).1 (.refl _)

private theorem no_tail_head {x y : V} (edge : (G).directed x y) : ¬ marks.heads y x :=
  edge.2.elim And.right (fun bid => bid.1.2)

private theorem spouse_heads {x y : V} (paired : Spouses G x y) : marks.heads x y ∧ marks.heads y x :=
  paired.elim And.right (fun reverse => ⟨reverse.2.2,reverse.2.1⟩)

private theorem opposite_arrows (dag : Acyclic circles) {x y : V}
    (a : (G).directed x y) (b : (G).directed y x) : False := by
  rcases a.2 with direct | circle
  · exact no_tail_head b direct.1
  rcases b.2 with direct | circleBack
  · exact no_tail_head a direct.1
  exact dag circle.2 (.tail (.refl y) circleBack.2)

private theorem arrow_and_spouse {x y : V}
    (a : (G).directed x y) (b : Spouses G x y) : False :=
  no_tail_head a (spouse_heads b).2

private theorem no_head_implies_circle {x y : V}
    (a : (G).directed x y) (headless : ¬ marks.heads x y) : circles.directed x y :=
  a.2.elim (fun decided => (headless decided.1).elim) And.right

private theorem triangle_next_arrow (mag : BaseMAG base) (balance : RecordedHeadBalance base marks)
    {x y z : V} (first : marks.heads x y) (second : (G).directed y z) (third : (G).directed z x) :
    marks.arrows y z := by
  apply Classical.byContradiction
  intro missing
  exact no_tail_head third (balance x y z (separate mag third.1).symm
    first second.1 ⟨no_tail_head second,missing⟩)

private theorem no_triangle (mag : BaseMAG base) (run : OrientationRun base marks)
    (balance : RecordedHeadBalance base marks) (dag : Acyclic circles) {x y z : V}
    (first : (G).directed x y) (second : (G).directed y z) (third : (G).directed z x) : False := by
  have sound := orientation_run_respects_marks mag run
  have fromHead {a b c : V} (ab : (G).directed a b) (bc : (G).directed b c)
      (ca : (G).directed c a) (head : marks.heads a b) : False := by
    have bcTail := triangle_next_arrow mag balance head bc ca
    have caTail := triangle_next_arrow mag balance (recorded_arrow_has_head run bcTail) ca ab
    have abTail := triangle_next_arrow mag balance (recorded_arrow_has_head run caTail) ab bc
    exact mag.acyclic _ _ (sound.arrows _ _ abTail)
      (.tail (.tail (.refl b) (sound.arrows _ _ bcTail)) (sound.arrows _ _ caTail))
  rcases first.2 with fwd | firstCircle
  · exact fromHead first second third fwd.1
  rcases second.2 with fwd | secondCircle
  · exact fromHead second third first fwd.1
  rcases third.2 with fwd | thirdCircle
  · exact fromHead third first second fwd.1
  exact dag firstCircle.2 (.tail (.tail (.refl y) secondCircle.2) thirdCircle.2)

private theorem no_almost_triangle (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) (balance : RecordedHeadBalance base marks)
    {x y z : V} (first : (G).directed x y) (second : (G).directed y z) (pair : Spouses G x z) : False := by
  have old := orientation_run_respects_marks mag run
  have fixed := spouse_heads pair
  have firstTail : marks.arrows x y := by
    apply Classical.byContradiction
    intro missing
    exact no_tail_head second (balance z x y (separate mag second.1).symm
      fixed.2 first.1 ⟨no_tail_head first,missing⟩)
  by_cases secondTail : marks.arrows y z
  · have basePair : Spouses base x z := by
      rcases old.heads _ _ fixed.1 with directed | spouse
      · exact (actual_arrow_excludes_head mag directed (old.heads _ _ fixed.2)).elim
      · exact spouse
    exact (mag.ancestral _ _ basePair).1
      (.tail (.tail (.refl x) (old.arrows _ _ firstTail)) (old.arrows _ _ secondTail))
  · exact sat _ _ (.r2HeadTail fixed.2 firstTail (flip_adj second.1) ⟨no_tail_head second,secondTail⟩)

private theorem concat_route {r : Rel V} {s x t : V} {before after : List V}
    (a : DirectedRoute r s before x) (b : DirectedRoute r x after t) :
    DirectedRoute r s (before ++ after) t := by
  induction a with
  | here => exact b
  | step e _ ih => exact .step e (ih b)

private theorem append_arrow {r : Rel V} {s x y : V} {before : List V}
    (path : DirectedRoute r s before x) (last : r x y) :
    DirectedRoute r s (before ++ [y]) y := concat_route path (.step last (.here y))

private theorem chord_shortens {g : Diagram V} {n : Nat}
    (least : ∀ m, BadRouteLength g m → n ≤ m)
    {s t x y : V} {before middle after : List V}
    (earlier : DirectedRoute g.directed s before x)
    (between : DirectedRoute g.directed x middle y)
    (later : DirectedRoute g.directed y after t) (closing : Closes g s t)
    (counts : before.length + middle.length + after.length = n)
    (strict : 1 < middle.length) (inside : middle.length < n) :
    ¬ GraphAdj g x y := by
  rintro (shortcut | back | spouses)
  · have shortened : DirectedRoute g.directed s (before ++ y :: after) t :=
      concat_route earlier (.step shortcut later)
    have tooShort := least _ ⟨s,t,_,shortened,closing,rfl⟩
    simp only [List.length_append,List.length_cons] at tooShort
    omega
  · exact Nat.not_lt_of_ge (least _ ⟨x,y,_,between,.inl back,rfl⟩) inside
  · exact Nat.not_lt_of_ge (least _ ⟨x,y,_,between,.inr spouses,rfl⟩) inside

private theorem force_recorded_tail (sat : Saturated base marks)
    {a b c : V} (previousHead : marks.heads a b) (next : (G).directed b c)
    (different : a ≠ c) (absent : ¬ GraphAdj base a c) : marks.arrows b c := by
  apply Classical.byContradiction
  intro missing
  exact sat _ _ (.r1 previousHead next.1 different absent ⟨no_tail_head next,missing⟩)

private theorem route_mark_propagation (run : OrientationRun base marks) (sat : Saturated base marks) (dag : Acyclic circles)
    (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj G x y)
    {s t : V} {n : Nat} (least : ∀ m, BadRouteLength G m → n ≤ m) (long : 2 < n)
    (closure : Closes G s t) {before after : List V} {prev x : V}
    (early : DirectedRoute (G).directed s before prev) (last : (G).directed prev x)
    (future : DirectedRoute (G).directed x after t)
    (size : before.length + 1 + after.length = n) :
    (marks.heads prev x → DirectedRoute marks.arrows x after t) ∧
      (((G).directed t s ∧ ¬ marks.heads t s) →
        ¬ marks.heads prev x ∧ DirectedRoute circles.directed x after t) := by
  induction future generalizing before prev with
  | here =>
    refine ⟨fun _ => .here _, ?_⟩
    rintro ⟨closing,notHead⟩
    refine ⟨?_,.here _⟩
    intro known
    have differs : prev ≠ s := fun eq => opposite_arrows dag last (eq.symm ▸ closing)
    have chord : ¬ GraphAdj G s prev := by
      refine chord_shortens least (.here s) early (.step last (.here _)) closure ?_ ?_ ?_
      all_goals simp only [List.length_nil,List.length_cons,Nat.zero_add] at size ⊢
      all_goals omega
    exact notHead (recorded_arrow_has_head run (force_recorded_tail sat known closing differs
      (fun e => chord ((skeleton _ _).mp (flip_adj e)))))
  | @step x y rest t next remaining ih =>
    have differs : prev ≠ y := fun eq => opposite_arrows dag last (eq.symm ▸ next)
    have shortPath : DirectedRoute (G).directed prev [x,y] y :=
      .step last (.step next (.here y))
    have counts : before.length + ([x,y] : List V).length + rest.length = n := by
      simp only [List.length_cons,List.length_nil] at size ⊢
      omega
    have abs : ¬ GraphAdj base prev y := fun e =>
      chord_shortens least early shortPath remaining closure counts (by simp) long ((skeleton _ _).mp e)
    have newSize : (before ++ [x]).length + 1 + rest.length = n := by
      simp only [List.length_append,List.length_cons,List.length_nil] at size ⊢
      omega
    have ready := ih closure (append_arrow early last) next newSize
    have nextMarked := fun known => force_recorded_tail sat known next differs abs
    refine ⟨fun known => .step (nextMarked known) (ready.1 (recorded_arrow_has_head run (nextMarked known))), ?_⟩
    intro closing
    have ⟨noNext, circlesTail⟩ := ready.2 closing
    exact ⟨fun knows => noNext (recorded_arrow_has_head run (nextMarked knows)),
      .step (no_head_implies_circle next noNext) circlesTail⟩

private theorem no_long_route (mag : BaseMAG base) (run : OrientationRun base marks)
    (sat : Saturated base marks) (dag : Acyclic circles)
    (skeleton : ∀ x y, GraphAdj base x y ↔ GraphAdj G x y)
    {s t : V} {n : Nat} (least : ∀ m, BadRouteLength G m → n ≤ m) (long : 2 < n)
    (closure : Closes G s t) {after : List V} (route : DirectedRoute (G).directed s after t)
    (size : after.length = n) : False := by
  have sound := orientation_run_respects_marks mag run
  cases route with
  | here => simp at size; omega
  | @step s x rest t first remaining =>
    have side : ([] : List V).length + 1 + rest.length = n := by
      simp only [List.length_cons,List.length_nil,Nat.zero_add] at size ⊢
      omega
    have scanned := route_mark_propagation run sat dag skeleton least long closure
      (.here s) first remaining side
    have supported (head : marks.heads t s) : False := by
      have different : t ≠ x := by
        intro eq
        subst t
        exact closure.elim (opposite_arrows dag first) (arrow_and_spouse first)
      have routeSize : ([x] : List V).length + rest.length + ([] : List V).length = n := by
        simp only [List.length_cons,List.length_nil,Nat.add_zero] at size ⊢
        omega
      have restLong : 1 < rest.length := by simp only [List.length_cons] at size; omega
      have restShort : rest.length < n := by simp only [List.length_cons] at size; omega
      have absent : ¬ GraphAdj base t x := fun e =>
        chord_shortens least (.step first (.here x)) remaining (.here t) closure routeSize restLong restShort
          ((skeleton x t).mp (flip_adj e))
      have firstFixed := force_recorded_tail sat head first different absent
      have all := scanned.1 (recorded_arrow_has_head run firstFixed)
      have reach := Ancestor.tail (.refl s) (sound.arrows _ _ firstFixed)
      have tailReached := ancestor_mono (fun {_ _} arrow => sound.arrows _ _ arrow) all.ancestor
      have ancestry := ancestor_trans reach tailReached
      rcases sound.heads _ _ head with oldArrow | oldPair
      · exact mag.acyclic _ _ oldArrow ancestry
      · exact (mag.ancestral _ _ oldPair).2 ancestry
    by_cases marked : marks.heads t s
    · exact supported marked
    · rcases closure with arrow | spouse
      · have ⟨notFirst,tail⟩ := scanned.2 ⟨arrow,marked⟩
        exact dag (no_head_implies_circle arrow marked)
          (Ancestor.tail (.refl s) (no_head_implies_circle first notFirst) |> fun reach =>
            ancestor_trans reach tail.ancestor)
      · exact marked (spouse_heads spouse).2

/-- Any acyclic, purely directed orientation of the double-circle part can
be glued back without directed or almost-directed cycles. -/
theorem recorded_completion_acyclic_ancestral (mag : BaseMAG base) (finite : Enumerated V)
    (run : OrientationRun base marks) (sat : Saturated base marks)
    (dag : Acyclic circles) (pure : ∀ x y, ¬ circles.bidirected x y)
    (sameCircles : ∀ x y, GraphAdj (recordedCircleSubdiagram base marks) x y ↔ GraphAdj circles x y) :
    Acyclic G ∧ ∀ x y, Spouses G x y → ¬ Ancestor (G).directed x y ∧ ¬ Ancestor (G).directed y x := by
  have balance := saturated_recorded_head_balance mag finite run sat
  have skeleton := complete_recorded_skeleton pure sameCircles
  have noBad : ¬ ∃ n, BadRouteLength G n := by
    intro bad
    obtain ⟨n,⟨s,t,through,route,closure,len⟩,minimum⟩ := nat_minimum bad
    by_cases long : 2 < n
    · exact no_long_route mag run sat dag skeleton minimum long closure route len
    · cases route with
      | here =>
        have loop : GraphAdj G s s := closure.elim (fun a => .inl a) (fun p => .inr (.inr p))
        exact separate mag ((skeleton s s).mpr loop) rfl
      | step first rest =>
        cases rest with
        | here => exact closure.elim (opposite_arrows dag first) (arrow_and_spouse first)
        | step second remains =>
          cases remains with
          | here =>
            exact closure.elim (no_triangle mag run balance dag first second)
              (no_almost_triangle mag run sat balance first second)
          | step _ _ => simp only [List.length_cons] at len; omega
  constructor
  · intro a b arrow returns
    obtain ⟨path,route⟩ := Ancestor.has_directed_route returns
    exact noBad ⟨path.length,b,a,path,route,.inl arrow,rfl⟩
  · intro a b pair
    constructor
    · intro reaches
      obtain ⟨path,route⟩ := Ancestor.has_directed_route reaches
      exact noBad ⟨path.length,a,b,path,route,.inr pair,rfl⟩
    · intro reaches
      obtain ⟨path,route⟩ := Ancestor.has_directed_route reaches
      exact noBad ⟨path.length,b,a,path,route,.inr (pair.elim Or.inr Or.inl),rfl⟩

#print axioms recorded_completion_acyclic_ancestral

end CtfLean.RecordedCompletionAncestry
