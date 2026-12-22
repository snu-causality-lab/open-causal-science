import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagAdjustmentCompletion

/-! A connection from a treatment set to an added covariate has a witness
whose other treatments are isolated, and whose retained treatment is
only a source or only a sink according to the first endpoint mark. -/

namespace NPAdjustment.JointPropensity.Normalize

open CtfLean.BowDownward CtfLean.MSeparation CtfLean.MaximalProjectionCompletion
open NPAdjustment.DagAdjustmentCompletion (dagView)
open NPAdjustment.ConditionII (ancestor_of_subrelation)

variable {V : Type}

def offTreatment (edge : Rel V) (treatment : V → Prop) : Rel V :=
  fun u v => edge u v ∧ ¬ treatment u ∧ ¬ treatment v

def endpointCut (edge : Rel V) (treatment : V → Prop) (a : V) (mark : Bool) : Rel V :=
  fun u v => edge u v ∧ (¬ treatment u ∨ (u = a ∧ mark = false)) ∧
    (¬ treatment v ∨ (v = a ∧ mark = true))

private theorem off_le_cut {edge : Rel V} {A : V → Prop} {a : V} {mark : Bool} :
    Subrel (offTreatment edge A) (endpointCut edge A a mark) :=
  fun {_ _} e => ⟨e.1, .inl e.2.1, .inl e.2.2⟩

private theorem marks_mono {old new : Rel V} (sub : Subrel old new) {x y : V} {i o : Bool}
    (mark : markedEdge (dagView old) x i y o) : markedEdge (dagView new) x i y o := by
  rcases mark with ⟨tail, head, e⟩ | ⟨head, tail, e⟩ | ⟨_, _, contradiction⟩
  · exact .inl ⟨tail, head, sub e⟩
  · exact .inr (.inl ⟨head, tail, sub e⟩)
  · exact (contradiction.elim id id).elim

private theorem active_mono {old new : Rel V} (sub : Subrel old new) {Z : V → Prop}
    {x y : V} {i o : Bool} {inside : List V}
    (walk : MixedWalk (dagView old) (ActiveAt (dagView old) Z) x i y o inside) :
    MixedWalk (dagView new) (ActiveAt (dagView new) Z) x i y o inside := by
  induction walk with
  | edge mark => exact .edge (marks_mono sub mark)
  | prepend mark turn _ ih =>
    refine .prepend (marks_mono sub mark) ⟨?_, turn.2⟩ ih
    intro both
    obtain ⟨q, hq, route⟩ := turn.1 both
    exact ⟨q, hq, ancestor_of_subrelation sub route⟩

private theorem marked_off {edge : Rel V} {A : V → Prop} {x y : V} {i o : Bool}
    (mark : markedEdge (dagView edge) x i y o) (hx : ¬ A x) (hy : ¬ A y) :
    markedEdge (dagView (offTreatment edge A)) x i y o := by
  rcases mark with ⟨tail, head, e⟩ | ⟨head, tail, e⟩ | ⟨_, _, impossible⟩
  · exact .inl ⟨tail, head, e, hx, hy⟩
  · exact .inr (.inl ⟨head, tail, e, hy, hx⟩)
  · exact (impossible.elim id id).elim

private theorem marked_chosen {edge : Rel V} {A : V → Prop} {x y : V} {i o : Bool}
    (mark : markedEdge (dagView edge) x i y o) (hy : ¬ A y) :
    markedEdge (dagView (endpointCut edge A x i)) x i y o := by
  rcases mark with ⟨tail, head, e⟩ | ⟨head, tail, e⟩ | ⟨_, _, impossible⟩
  · exact .inl ⟨tail, head, e, .inr ⟨rfl, tail⟩, .inl hy⟩
  · exact .inr (.inl ⟨head, tail, e, .inl hy, .inr ⟨rfl, head⟩⟩)
  · exact (impossible.elim id id).elim

private def before (edge : Rel V) (Z : V → Prop) : Rel V := fun u v => edge u v ∧ ¬ Z u

/-- Stop a directed activation route at the first treatment or conditioned
vertex. The treatment case reaches its endpoint by incoming arrows. -/
private theorem activation_prefix {edge : Rel V} {A Z : V → Prop} {x y : V}
    (hx : ¬ A x) (p : Ancestor edge x y) :
    (∃ q, Z q ∧ Ancestor (offTreatment edge A) x q) ∨
    (∃ a, A a ∧ Ancestor (before (endpointCut edge A a true) Z) x a) ∨
    (Ancestor (before (offTreatment edge A) Z) x y ∧ ¬ A y ∧ ¬ Z y) := by
  classical
  induction p with
  | refl =>
    by_cases hz : Z x
    · exact .inl ⟨x, hz, .refl _⟩
    · exact .inr (.inr ⟨.refl _, hx, hz⟩)
  | @tail v w _ e ih =>
    rcases ih with opened | found | ⟨initial, vOff, vOpen⟩
    · exact .inl opened
    · exact .inr (.inl found)
    · by_cases wTreated : A w
      · have initial' : Ancestor (before (endpointCut edge A w true) Z) x v :=
          ancestor_of_subrelation (fun {_ _} link => ⟨off_le_cut link.1, link.2⟩) initial
        exact .inr (.inl ⟨w, wTreated, .tail initial'
          ⟨⟨e, .inl vOff, .inr ⟨rfl, rfl⟩⟩, vOpen⟩⟩)
      · have tail : offTreatment edge A v w := ⟨e, vOff, wTreated⟩
        by_cases wSelected : Z w
        · exact .inl ⟨w, wSelected, .tail (ancestor_of_subrelation (fun {_ _} h => h.1) initial) tail⟩
        · exact .inr (.inr ⟨.tail initial ⟨tail, vOpen⟩, wTreated, wSelected⟩)

private theorem activation_in_off_or_to_treatment {edge : Rel V} {A Z : V → Prop} {x : V}
    (hx : ¬ A x) (opened : AncestorOfCondition (dagView edge) Z x) :
      AncestorOfCondition (dagView (offTreatment edge A)) Z x ∨
      ∃ a, A a ∧ Ancestor (before (endpointCut edge A a true) Z) x a := by
  obtain ⟨q, hq, route⟩ := opened
  rcases activation_prefix hx route with retained | found | ⟨_, _, absent⟩
  · exact .inl retained
  · exact .inr found
  · exact (absent hq).elim

private theorem reverse_before {edge : Rel V} {Z : V → Prop} {x y : V}
    (different : x ≠ y) (p : Ancestor (before edge Z) x y) :
    ¬ Z x ∧ ∃ inside, MixedWalk (dagView edge) (ActiveAt (dagView edge) Z) y true x false inside := by
  classical
  induction p with
  | refl => exact (different rfl).elim
  | @tail v w _ arrow ih =>
    have first : markedEdge (dagView edge) w true v false := .inr (.inl ⟨rfl, rfl, arrow.1⟩)
    by_cases next : x = v
    · subst v
      exact ⟨arrow.2, [], .edge first⟩
    · obtain ⟨xOpen, rest, walk⟩ := ih next
      exact ⟨xOpen, v :: rest,
        .prepend first ⟨fun both => Bool.noConfusion both.1, fun _ => arrow.2⟩ walk⟩

private def Found (edge : Rel V) (A Z : V → Prop) (y : V) (o : Bool) : Prop :=
  ∃ a i inside, A a ∧ MixedWalk (dagView (endpointCut edge A a i))
    (ActiveAt (dagView (endpointCut edge A a i)) Z) a i y o inside

private theorem extend_off_walk {edge : Rel V} {A Z : V → Prop} {x next y : V}
    {i incoming outgoing o : Bool} {rest : List V} (hnext : ¬ A next)
    (mark : markedEdge (dagView edge) x i next incoming)
    (turn : ActiveAt (dagView (offTreatment edge A)) Z next incoming outgoing)
    (suffix : MixedWalk (dagView (offTreatment edge A)) (ActiveAt (dagView (offTreatment edge A)) Z)
      next outgoing y o rest) :
    Found edge A Z y o ∨ (¬ A x ∧ ∃ inside, MixedWalk (dagView (offTreatment edge A))
      (ActiveAt (dagView (offTreatment edge A)) Z) x i y o inside) := by
  classical
  by_cases hx : A x
  · have lifted : ActiveAt (dagView (endpointCut edge A x i)) Z next incoming outgoing := by
      refine ⟨?_, turn.2⟩
      intro both
      obtain ⟨q, selected, route⟩ := turn.1 both
      exact ⟨q, selected, ancestor_of_subrelation off_le_cut route⟩
    exact .inl ⟨x, i, next :: rest, hx,
      .prepend (marked_chosen mark hnext) lifted (active_mono off_le_cut suffix)⟩
  · exact .inr ⟨hx, next :: rest, .prepend (marked_off mark hx hnext) turn suffix⟩

private theorem normalization_or_off {edge : Rel V} {A Z : V → Prop} {x y : V}
    {i o : Bool} {inside : List V} (yOff : ¬ A y)
    (walk : MixedWalk (dagView edge) (ActiveAt (dagView edge) Z) x i y o inside) :
    Found edge A Z y o ∨ (¬ A x ∧ ∃ inside, MixedWalk (dagView (offTreatment edge A))
      (ActiveAt (dagView (offTreatment edge A)) Z) x i y o inside) := by
  classical
  induction walk with
  | @edge s t i o mark =>
    by_cases hs : A s
    · exact .inl ⟨s, i, [], hs, .edge (marked_chosen mark yOff)⟩
    · exact .inr ⟨hs, [], .edge (marked_off mark hs yOff)⟩
  | @prepend s next t i incoming outgoing o rest mark turn _ ih =>
    rcases ih yOff with found | ⟨nextOff, rest', suffix⟩
    · exact .inl found
    · by_cases collider : incoming = true ∧ outgoing = true
      · obtain ⟨rfl, rfl⟩ := collider
        rcases activation_in_off_or_to_treatment nextOff (turn.1 ⟨rfl, rfl⟩) with kept | ⟨a, ha, route⟩
        · exact extend_off_walk nextOff mark ⟨fun _ => kept, turn.2⟩ suffix
        · have different : next ≠ a := fun eq => nextOff (eq.symm ▸ ha)
          obtain ⟨nextOpen, front, reverse⟩ := reverse_before different route
          have turnAtNext : ActiveAt (dagView (endpointCut edge A a true)) Z next false true :=
            ⟨fun both => Bool.noConfusion both.1, fun _ => nextOpen⟩
          exact .inl ⟨a, true, front ++ next :: rest', ha,
            reverse.join turnAtNext (active_mono off_le_cut suffix)⟩
      · exact extend_off_walk nextOff mark ⟨fun both => (collider both).elim, turn.2⟩ suffix

/-- Normalize a graph-level association witness without giving any random
role to other treatment components. The result needs only an active walk,
so a splice is allowed to create repeated nontreatment vertices. -/
theorem active_from_treatments {edge : Rel V} {A Z : V → Prop} {y : V}
    (yOff : ¬ A y) (link : ∃ a, A a ∧ ActiveWalk (dagView edge) Z a y) :
    ∃ a i o inside, A a ∧ MixedWalk (dagView (endpointCut edge A a i))
      (ActiveAt (dagView (endpointCut edge A a i)) Z) a i y o inside := by
  obtain ⟨a, ha, i, o, inside, path⟩ := link
  rcases normalization_or_off yOff path with found | ⟨off, _⟩
  · obtain ⟨a', i', inside', ha', path'⟩ := found
    exact ⟨a', i', o, inside', ha', path'⟩
  · exact (off ha).elim

end NPAdjustment.JointPropensity.Normalize

#print axioms NPAdjustment.JointPropensity.Normalize.active_from_treatments
