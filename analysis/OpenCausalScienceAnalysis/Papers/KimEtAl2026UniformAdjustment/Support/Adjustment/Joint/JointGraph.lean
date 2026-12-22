import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.DagAdjustmentCompletion

namespace NPAdjustment.JointGraph

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.ConditionII NPAdjustment.HiddenTerminalCuts
open NPAdjustment.DagAdjustmentCompletion (dagView separated_iff_moral_disconnected)

variable {V : Type}

/-- Directed reachability using arrows whose endpoints are not treatments. -/
def UntreatedPath (edge : Rel V) (treatment : V → Prop) : Rel V :=
  Ancestor (fun x v => edge x v ∧ ¬ treatment x ∧ ¬ treatment v)

/-- A non-treatment vertex on a directed path from a treatment to the outcome
that meets no other treatment. -/
def CausalNode (edge : Rel V) (treatment : V → Prop) (y w : V) : Prop :=
  ¬ treatment w ∧ ∃ a h, treatment a ∧ edge a h ∧ ¬ treatment h ∧
    UntreatedPath edge treatment h w ∧ UntreatedPath edge treatment w y

def Forbidden (edge : Rel V) (treatment : V → Prop) (y v : V) : Prop :=
  treatment v ∨ ∃ w, CausalNode edge treatment y w ∧ Ancestor edge w v

/-- Delete exactly the first arrows on proper directed treatment-outcome paths. -/
def Backdoor (edge : Rel V) (treatment : V → Prop) (y : V) : Rel V :=
  fun x v => edge x v ∧ ¬ (treatment x ∧ ¬ treatment v ∧ UntreatedPath edge treatment v y)

def Valid (edge : Rel V) (treatment : V → Prop) (y : V) (adjust : V → Prop) : Prop :=
  (∀ v, adjust v → ¬ Forbidden edge treatment y v) ∧
  ∀ a, treatment a → MSeparated (dagView (Backdoor edge treatment y)) adjust a y

private theorem ancestor_map {edge edge' : Rel V} (sub : Subrel edge edge') {x v : V}
    (p : Ancestor edge x v) : Ancestor edge' x v := by
  induction p with
  | refl => exact .refl _
  | tail _ link ih => exact .tail ih (sub link)

private theorem ancestor_append {edge : Rel V} {x u v : V}
    (before : Ancestor edge x u) (after : Ancestor edge u v) : Ancestor edge x v := by
  induction after with
  | refl => exact before
  | tail _ link ih => exact .tail ih link

private theorem first_treatment_or_path {edge : Rel V} {treatment : V → Prop} {w a : V}
    (path : Ancestor edge w a) :
      (∃ t, treatment t ∧ Ancestor (fun x v => edge x v ∧ ¬ treatment x) w t) ∨
      (Ancestor (fun x v => edge x v ∧ ¬ treatment x) w a ∧ ¬ treatment a) := by
  induction path with
  | refl =>
    by_cases hw : treatment w
    · exact .inl ⟨w, hw, .refl _⟩
    · exact .inr ⟨.refl _, hw⟩
  | @tail u v _ link ih =>
    rcases ih with reached | ⟨route, hu⟩
    · exact .inl reached
    · have extended := Ancestor.tail route ⟨link, hu⟩
      by_cases hv : treatment v
      · exact .inl ⟨v, hv, extended⟩
      · exact .inr ⟨extended, hv⟩

private theorem reaches_first_treatment {edge : Rel V} {treatment : V → Prop} {w a : V}
    (path : Ancestor edge w a) (ha : treatment a) :
      ∃ t, treatment t ∧ Ancestor (fun x v => edge x v ∧ ¬ treatment x) w t := by
  rcases first_treatment_or_path (treatment := treatment) path with reached | ⟨_, hn⟩
  · exact reached
  · exact (hn ha).elim

private theorem moral_reach_of_directed_arm {edge h : Rel V} {w x a y : V}
    {adjust : V → Prop} (sub : Subrel h edge) (irrefl : ∀ v, ¬ h v v)
    (outside : ∀ v, Ancestor edge w v → ¬ adjust v)
    (arm : Ancestor h w x) (within : AncestorClosure (dagView h) a y adjust x) :
    Reach (Residual (MoralEdge h (AncestorClosure (dagView h) a y adjust)) adjust) w x := by
  induction arm with
  | refl => exact .refl
  | @tail u v before link ih =>
    have uWithin : AncestorClosure (dagView h) a y adjust u := by
      obtain ⟨target, ht, towards⟩ := within
      exact ⟨target, ht, ancestor_append (.tail (.refl u) link) towards⟩
    have distinct : u ≠ v := by
      intro same
      subst v
      exact irrefl u link
    have wu := ancestor_map sub before
    exact .step (ih uWithin) (.inl ⟨⟨distinct, uWithin, within, .inl link⟩,
      outside u wu, outside v (.tail wu (sub link))⟩)

/-- If adjustment is possible, no proper causal vertex has a treatment
among its descendants. The two directed arms give residual moral connectivity
between the first treatment reached and the outcome. -/
theorem no_forbidden_ancestor_of_treatment {edge : Rel V} {treatment adjust : V → Prop}
    {y w a : V} (irrefl : ∀ v, ¬ edge v v) (yNotTreatment : ¬ treatment y)
    (valid : Valid edge treatment y adjust) (causal : CausalNode edge treatment y w)
    (ha : treatment a) : ¬ Ancestor edge w a := by
  intro wa
  obtain ⟨t, ht, wt⟩ := reaches_first_treatment wa ha
  have wy : UntreatedPath edge treatment w y := by
    rcases causal with ⟨_, _, _, _, _, _, _, path⟩
    exact path
  let h := Backdoor edge treatment y
  have hsub : Subrel h edge := fun {_ _} link => link.1
  have hirrefl : ∀ v, ¬ h v v := fun v link => irrefl v link.1
  have wt' : Ancestor h w t := ancestor_map (fun {_ _} link =>
    ⟨link.1, fun deleted => link.2 deleted.1⟩) wt
  have wy' : Ancestor h w y := ancestor_map (fun {_ _} link =>
    ⟨link.1, fun deleted => link.2.1 deleted.1⟩) wy
  have outside (v : V) (path : Ancestor edge w v) : ¬ adjust v :=
    fun hz => valid.1 v hz (.inr ⟨w, causal, path⟩)
  have tNotAdjusted : ¬ adjust t := fun hz => valid.1 t hz (.inl ht)
  have yNotAdjusted : ¬ adjust y := outside y (ancestor_map hsub wy')
  have different : t ≠ y := fun e => yNotTreatment (e ▸ ht)
  have tArm := moral_reach_of_directed_arm hsub hirrefl outside wt'
    (a := t) (y := y) ⟨t, .inl rfl, .refl _⟩
  have yArm := moral_reach_of_directed_arm hsub hirrefl outside wy'
    (a := t) (y := y) ⟨y, .inr (.inl rfl), .refl _⟩
  exact (separated_iff_moral_disconnected h hirrefl t y adjust
    different tNotAdjusted yNotAdjusted).mp (valid.2 t ht) (tArm.reverse.append yArm)

end NPAdjustment.JointGraph

#print axioms NPAdjustment.JointGraph.no_forbidden_ancestor_of_treatment
