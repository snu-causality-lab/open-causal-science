module
public import OpenCausalScience.Papers.ClaassenBucur2022.OrderedTriples
public import OpenCausalScience.Papers.WangQinZhou2023.LocalBackgroundKnowledge
public import OpenCausalScience.Papers.Zhang2008OrientationRules.Orientations

/-! # The R4′ endpoint condition in Figure 1

The proceedings' rule accepts any mark at the source of the arrow into
the target. The supplement restricts that endpoint to a circle. Figure 1
already has an arrowhead at that endpoint after the core-PAG step.

Sources:
https://proceedings.mlr.press/v180/claassen22a/claassen22a.pdf#page=4
https://proceedings.mlr.press/v180/claassen22a/claassen22a-supp.pdf#page=2
-/

namespace OpenCausalScience.Papers.ClaassenBucur2022.R4Prime

open WangQinZhou2023.LocalBackgroundKnowledge (PMG Mark)
open Zhang2008OrientationRules.Orientations (AncestralMarks Directed)
open MixedGraph (Reach)
open OrderedTriples.Figure1 (atOrder graph)

@[expose] public section

variable {n : Nat}

def ParentDistrictEdge (P : PMG n) (target a b : Fin n) : Prop :=
  P.Directed a target ∧ P.Directed b target ∧ P.ArrowInto a b ∧ P.ArrowInto b a

def PrintedTrigger (P : PMG n) (x first target source last : Fin n) : Prop :=
  P.ArrowInto x first ∧ ¬ P.Adjacent x target ∧
    P.Directed first target ∧ P.Directed last target ∧
    Reach (ParentDistrictEdge P target) first last ∧
    P.ArrowInto source target ∧ P.ArrowInto source last

def SupplementTrigger (P : PMG n) (x first target source last : Fin n) : Prop :=
  PrintedTrigger P x first target source last ∧ P.markAt source target = some .circle

namespace Figure1

/-- Definition 4 applied to the ordered triples of Table 1, before R1. -/
def core : PMG 5 where
  markAt u v :=
    match u.val, v.val with
    | 0, 1 | 1, 4 | 4, 2 | 3, 2 => some .circle
    | 2, 4 => some .tail
    | 1, 0 | 1, 2 | 2, 1 | 2, 3 | 3, 4 | 4, 3 | 4, 1 => some .arrow
    | _, _ => none
  loop_free := by decide
  same_adjacencies := by decide

/-- Table 1's positive-order entries are already stored with their
discriminating-path target last. -/
def tableCoreMark (u v : Fin 5) : Option Mark :=
  let unshielded := (atOrder 0 true).any fun (a, middle, c) =>
    u == middle && (v == a || v == c)
  let higherCollider := ((atOrder 1 true) ++ (atOrder 2 true)).any fun (_, middle, target) =>
    u == middle && v == target
  let higherNoncollider := ((atOrder 1 false) ++ (atOrder 2 false)).any fun (_, middle, target) =>
    u == middle && v == target
  if !graph.adjacent u v then none
  else if unshielded || higherCollider then some .arrow
  else if higherNoncollider then some .tail
  else some .circle

set_option maxRecDepth 6000 in
theorem core_from_table_one : ∀ u v : Fin 5, tableCoreMark u v = core.markAt u v := by
  decide +kernel

/-- The R1 step sets B → E, then C *→ B → E lets R2 set the
head at E on C–E. The chain C → E ↔ D then gives the head at D on C–D. -/
def afterR1R2 : PMG 5 where
  markAt u v :=
    if u == 1 && v == 4 then some .tail
    else if (u == 4 || u == 3) && v == 2 then some .arrow
    else core.markAt u v
  loop_free := by decide
  same_adjacencies := by decide

theorem core_and_r1_r2 :
    core.ArrowInto 0 1 ∧ core.markAt 1 4 = some .circle ∧
    ¬ core.Adjacent 0 4 ∧ afterR1R2.Directed 1 4 ∧
    core.ArrowInto 2 1 ∧ core.markAt 4 2 = some .circle ∧
    afterR1R2.Directed 2 4 ∧ core.ArrowInto 4 3 ∧ core.markAt 3 2 = some .circle ∧
    afterR1R2.ArrowInto 2 3 ∧
    ∀ u v : Fin 5, (u, v) ≠ (1, 4) → (u, v) ≠ (4, 2) → (u, v) ≠ (3, 2) →
      afterR1R2.markAt u v = core.markAt u v := by
  simp only [PMG.ArrowInto, PMG.Adjacent, PMG.Directed]
  decide +kernel

/-- The only circle after the R1 and R2 steps is at A on A–B, where there is no
incoming arrowhead into A. No R1, R2 or R3 configuration can refine it. -/
theorem after_r1_r2_only_circle (u v : Fin 5) :
    afterR1R2.markAt u v = some .circle → u = 0 ∧ v = 1 := by
  exact (by decide +kernel : ∀ a b : Fin 5,
    afterR1R2.markAt a b = some .circle → a = 0 ∧ b = 1) u v

theorem no_head_into_remaining_circle (u v w : Fin 5)
    (circle : afterR1R2.markAt u v = some .circle) : ¬ afterR1R2.ArrowInto w u := by
  obtain ⟨rfl, _⟩ := after_r1_r2_only_circle u v circle
  unfold PMG.ArrowInto
  exact (by decide +kernel : ∀ a : Fin 5, afterR1R2.markAt 0 a ≠ some .arrow) w

/-- The district B ↔ C has both B and C as parents of E. The printed
trigger runs with x=A, first=B, target=E, source=D, last=C. Its requested
tail at D conflicts with the head already there in the core PAG. -/
theorem printed_requests_tail_at_head :
    PrintedTrigger afterR1R2 0 1 4 3 2 ∧
    core.markAt 3 4 = some .arrow ∧ afterR1R2.markAt 3 4 = some .arrow ∧
    graph.marks 3 4 = some (true, true) ∧ ¬ SupplementTrigger afterR1R2 0 1 4 3 2 := by
  refine ⟨⟨rfl, ?_, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, rfl, rfl⟩, rfl, rfl, rfl, ?_⟩
  · unfold PMG.Adjacent
    decide
  · exact .extend (.refl 1) ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  · intro guarded
    have conflict : afterR1R2.markAt 3 4 = some .circle := guarded.2
    contradiction

private def separatedBy (u v : Fin 5) : BitVec 5 :=
  if (u == 0 && v == 4) || (u == 4 && v == 0) then 6 else 0

theorem source_mag_has_separators : graph.HasSeparators := by
  intro u v distinct nonadjacent
  have checked : ∀ a b : Fin 5, a ≠ b → graph.adjacent a b = false →
      MarkedGraph.LegalQuery a b (separatedBy a b) ∧
        graph.mConnected a b (separatedBy a b) = false := by
    unfold MarkedGraph.LegalQuery
    decide +kernel
  exact ⟨_, (checked u v distinct nonadjacent).1,
    (graph.mConnected_false_iff _ _ _).mp (checked u v distinct nonadjacent).2⟩

theorem source_mag_ancestral : AncestralMarks graph := by
  constructor
  · intro u v w line
    exact (by decide +kernel : ∀ a b c : Fin 5,
      graph.marks a b = some (false, false) → graph.arrowheadAt a c = false) u v w line
  · intro u v path head
    let reaches : Fin 5 → Fin 5 → Bool := fun a b =>
      a == b || (a == 0 && b == 1) ||
        ((a == 0 || a == 1 || a == 2) && b == 4)
    have reflCheck : ∀ a : Fin 5, reaches a a = true := by decide +kernel
    have transCheck : ∀ a b c : Fin 5,
        reaches a b = true → graph.marks b c = some (false, true) → reaches a c = true := by
      decide +kernel
    have headCheck : ∀ a b : Fin 5, reaches a b = true → graph.arrowheadAt a b = false := by
      decide +kernel
    have sound : reaches u v = true := by
      clear head
      induction path with
      | refl => exact reflCheck _
      | extend _ edge ih => exact transCheck _ _ _ ih edge
    exact Bool.noConfusion ((headCheck u v sound).symm.trans head)

end Figure1

/-- B ↔ M ↔ C with B and C parents of E. The middle vertex M is outside
the induced parent graph. Vertices are ordered B, M, C, E. -/
def bridgedDistrict : PMG 4 where
  markAt u v :=
    match u.val, v.val with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 | 3, 0 | 3, 2 => some .arrow
    | 0, 3 | 2, 3 => some .tail
    | _, _ => none
  loop_free := by decide
  same_adjacencies := by decide

theorem parent_district_uses_only_parents :
    Reach (fun a b => bridgedDistrict.ArrowInto a b ∧ bridgedDistrict.ArrowInto b a) 0 2 ∧
    bridgedDistrict.Directed 0 3 ∧ bridgedDistrict.Directed 2 3 ∧
    ¬ Reach (ParentDistrictEdge bridgedDistrict 3) 0 2 := by
  have first : Reach (fun a b => bridgedDistrict.ArrowInto a b ∧ bridgedDistrict.ArrowInto b a) 0 1 :=
    .extend (.refl 0) ⟨rfl, rfl⟩
  refine ⟨.extend first ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_⟩
  have noNext : ∀ v : Fin 4, ¬ ParentDistrictEdge bridgedDistrict 3 0 v := by
    simp only [ParentDistrictEdge, PMG.Directed, PMG.ArrowInto]
    decide +kernel
  have stays {v : Fin 4} (p : Reach (ParentDistrictEdge bridgedDistrict 3) 0 v) : v = 0 := by
    induction p with
    | refl => rfl
    | extend _ edge ih =>
      exact (noNext _ (ih ▸ edge)).elim
  exact fun p => (by decide : (2 : Fin 4) ≠ 0) (stays p)

end

end OpenCausalScience.Papers.ClaassenBucur2022.R4Prime
