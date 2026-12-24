import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RecordedBalanceDiscriminatingPrefix

/-! A recorded collider spine terminating at a circle cannot have a
nonneighbor of the circle vertex when all reverse heads are absent. -/

namespace CtfLean.RecordedBalanceSpineAdjacency

open BowDownward LatentProjection MSeparation
open LEGMarkSelection LEGMarkEquivalence
open OrientationRuleRun OrientationRuleSaturation RecordedCircleCompletion RecordedHeadBalanceCases
open RecordedBalanceDiscriminatingPrefix

variable {V : Type} {base : Diagram V} {marks : Marks V}

inductive RecordedSpouseRoute (marks : Marks V) : V → List V → V → Prop
  | here (x : V) : RecordedSpouseRoute marks x [] x
  | step : marks.heads x y → marks.heads y x → RecordedSpouseRoute marks y rest last →
      RecordedSpouseRoute marks x (y :: rest) last

theorem add_final_spouse {s p c t : V} {prior : List V}
    (path : ColliderParentPrefix marks t s prior p) (parent : marks.arrows p t)
    (intoC : marks.heads p c) (intoP : marks.heads c p) :
    ColliderParentPrefix marks t s (prior ++ [p]) c := by
  induction path with
  | edge incoming => exact .prepend incoming parent intoP (.edge intoC)
  | @prepend _ _ next _ incoming direct opposite _ ih =>
    cases next <;> exact .prepend incoming direct opposite (ih parent intoC intoP)

private theorem next_parent (sat : Saturated base marks) {s p c z : V} {prior : List V}
    (path : ColliderParentPrefix marks z s prior p) (parent : marks.arrows p z)
    (incoming : marks.heads c p) (edge : GraphAdj base c z) (noHead : ¬ marks.heads z c)
    (simple : (s :: (prior ++ [p,c,z])).Nodup) (absent : ¬ GraphAdj base s z) :
    marks.arrows c z := by
  apply Classical.byContradiction
  intro noTail
  have prospective : DiscriminatingAntecedent base marks s p c z prior :=
    ⟨path,parent,incoming,edge,simple,absent⟩
  by_cases collider : TripleCollider base p c z
  · exact sat _ _ (.r4Collider prospective ⟨noHead,noTail⟩ collider)
  · exact sat _ _ (.r4Noncollider prospective ⟨noHead,noTail⟩ collider)

private theorem propagate_parent (sat : Saturated base marks) {start first final z : V}
    {before after : List V} (future : RecordedSpouseRoute marks first after final)
    (initial : ColliderParentPrefix marks z start before first)
    (firstParent : marks.arrows first z)
    (distinct : (start :: (before ++ first :: (after ++ [z]))).Nodup)
    (separated : ¬ GraphAdj base start z)
    (later : ∀ x ∈ after, GraphAdj base x z ∧ ¬ marks.heads z x)
    (circle : marks.circleAt z final) : False := by
  induction future generalizing before with
  | here => exact circle.2 firstParent
  | @step first next tail final forward backward suffix ih =>
    have onSuffix := later next List.mem_cons_self
    have extended := add_final_spouse initial firstParent forward backward
    have simpleShort : (start :: (before ++ [first, next, z])).Nodup := by
      have drops : (before ++ first :: next :: [z]).Sublist (before ++ first :: next :: (tail ++ [z])) :=
        ((List.sublist_append_right tail [z]).cons_cons next |>.cons_cons first).append_left before
      exact (drops.cons_cons start).nodup distinct
    have parent := next_parent sat initial firstParent backward onSuffix.1 onSuffix.2 simpleShort separated
    have longSimple : (start :: ((before ++ [first]) ++ next :: (tail ++ [z]))).Nodup := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using distinct
    exact ih extended parent longSimple (fun x seen => later x (List.mem_cons_of_mem _ seen)) circle

private theorem nonneighbor_impossible (sat : Saturated base marks) {start first final z : V}
    {after : List V} (incoming : marks.heads start first)
    (future : RecordedSpouseRoute marks first after final)
    (distinct : (start :: first :: (after ++ [z])).Nodup) (nonneighbor : ¬ GraphAdj base start z)
    (neighbor : ∀ x ∈ first :: after, GraphAdj base x z ∧ ¬ marks.heads z x)
    (circle : marks.circleAt z final) : False := by
  have unlike : start ≠ z := by
    intro equal
    subst start
    exact (List.nodup_cons.mp distinct).1 (List.mem_cons_of_mem _
      (List.mem_append_right _ List.mem_cons_self))
  obtain ⟨edge, noHead⟩ := neighbor first List.mem_cons_self
  have parent : marks.arrows first z := by
    apply Classical.byContradiction
    intro absent
    exact sat _ _ (.r1 incoming edge unlike nonneighbor ⟨noHead,absent⟩)
  exact propagate_parent sat future (.edge incoming) parent distinct nonneighbor
    (fun x seen => neighbor x (List.mem_cons_of_mem _ seen)) circle

private theorem spine_neighbors (sat : Saturated base marks) {first final z : V}
    {after : List V} (route : RecordedSpouseRoute marks first after final)
    (distinct : (first :: (after ++ [z])).Nodup) (adjFinal : GraphAdj base final z)
    (noHeads : ∀ x ∈ first :: after, ¬ marks.heads z x) (circle : marks.circleAt z final) :
    ∀ x ∈ first :: after, GraphAdj base x z := by
  induction route with
  | here =>
    intro x seen
    cases List.mem_singleton.mp seen
    exact adjFinal
  | @step first next tail final forward _ suffix ih =>
    have noLater : ∀ x ∈ next :: tail, ¬ marks.heads z x :=
      fun x seen => noHeads x (List.mem_cons_of_mem _ seen)
    have others := ih (List.nodup_cons.mp distinct).2 adjFinal noLater circle
    intro x seen
    rcases List.mem_cons.mp seen with rfl | onward
    · apply Classical.byContradiction
      intro absent
      exact nonneighbor_impossible sat forward suffix distinct absent
        (fun x seen => ⟨others x seen, noLater x seen⟩) circle
    · exact others x onward

theorem prefix_backbone {s p t : V} {prior : List V}
    (route : ColliderParentPrefix marks t s prior p) (reverse : marks.heads (prior.headD p) s) :
    RecordedSpouseRoute marks s (prior ++ [p]) p := by
  induction route with
  | edge forward =>
    exact .step forward reverse (.here _)
  | prepend incoming _ backward _ ih =>
    exact .step incoming reverse (ih backward)

theorem prefix_first_head {s p t : V} {prior : List V}
    (route : ColliderParentPrefix marks t s prior p) :
    marks.heads s (prior.headD p) := by
  cases route with
  | edge mark => exact mark
  | prepend mark _ _ _ => exact mark

/-- Each vertex from the discriminating path's source to its last
collider-parent has an edge to the unresolved circle vertex. -/
theorem recorded_discrimination_spine_adjacent_to_circle (mag : BaseMAG base)
    (saturated : Saturated base marks) {s p c t z : V} {prior : List V}
    (failure : HeadBalanceFailure base marks t c z)
    (rule : DiscriminatingAntecedent base marks s p c t prior) (intoC : marks.heads p c) :
    GraphAdj base s z ∧ ∀ q ∈ prior ++ [p], GraphAdj base q z := by
  obtain ⟨different, outside, noSpineHeads⟩ :=
    recorded_discrimination_excludes_head_into_spine mag saturated failure rule
  have withoutTarget : (s :: (prior ++ [p,c])).Nodup := by
    apply List.Sublist.nodup _ rule.simple
    exact (((List.sublist_append_left [p,c] [t]).append_left prior).cons_cons s)
  have all : (s :: (prior ++ [p,c,z])).Nodup := by
    have fresh : z ∉ s :: (prior ++ [p,c]) := fun present => by
      rcases List.mem_cons.mp present with atSource | rest
      · exact different atSource
      · exact outside (List.mem_append.mp rest |>.elim (List.mem_append_left _)
          (fun h => List.mem_append_right _ (List.mem_append_left [t] h)))
    have added : ((s :: (prior ++ [p,c])) ++ [z]).Nodup :=
      List.nodup_append.mpr ⟨withoutTarget, by simp, ?_⟩
    · simpa only [List.cons_append, List.append_assoc, List.cons_append, List.nil_append] using added
    · intro a seen b last eq
      subst b
      exact fresh ((List.mem_singleton.mp last) ▸ seen)
  have noHead (q : V) (appears : q ∈ prior ++ [p,c]) : ¬ marks.heads z q := by
    rw [show [p,c] = [p] ++ [c] by rfl, ← List.append_assoc] at appears
    rcases List.mem_append.mp appears with earlier | last
    · exact noSpineHeads q earlier
    · obtain rfl := List.mem_singleton.mp last
      exact failure.circle.1
  have extended := add_final_spouse rule.prefixPath rule.parent intoC rule.toParent
  have spine_nonempty : prior ++ [p] ≠ [] := by simp
  generalize shape : prior ++ [p] = spine at extended spine_nonempty
  cases spine with
  | nil => exact (spine_nonempty rfl).elim
  | cons first rest =>
    have form : prior ++ [p,c] = first :: (rest ++ [c]) := by
      rw [show [p,c] = [p] ++ [c] by rfl, ← List.append_assoc, shape]
      rfl
    cases extended with
    | prepend intoFirst _ reverse remaining =>
      have whole : (s :: first :: ((rest ++ [c]) ++ [z])).Nodup := by
        rw [show prior ++ [p,c,z] = (prior ++ [p]) ++ [c,z] by simp, shape] at all
        simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using all
      have later (q : V) (seen : q ∈ first :: (rest ++ [c])) : ¬ marks.heads z q :=
        noHead q (form.symm ▸ seen)
      have route := prefix_backbone remaining reverse
      have neighbors := spine_neighbors saturated route (List.nodup_cons.mp whole).2 failure.next later failure.circle
      refine ⟨?_, ?_⟩
      · apply Classical.byContradiction
        intro absent
        exact nonneighbor_impossible saturated intoFirst route whole absent
          (fun q seen => ⟨neighbors q seen,later q seen⟩) failure.circle
      · intro q seen
        exact neighbors q (List.mem_append_left [c] seen)

#print axioms recorded_discrimination_spine_adjacent_to_circle

end CtfLean.RecordedBalanceSpineAdjacency
