module
public import OpenCausalScience.Papers.TianPearl2003.AncestralMarginal
public import OpenCausalScience.Papers.ShpitserPearl2009.FrontDoorETT

/-! A fixed copy of the treatment supplies its children's inputs while
the original treatment keeps its factual parents. This is the causal
query reduction used by Shpitser and Pearl (2009). -/

namespace OpenCausalScience.Papers.ShpitserPearl2009.TreatmentCopy

open TianPearl2003.AncestralMarginal (Setting evaluate mass)

@[expose] public section

variable {n : Nat} {Ω : Type}

def cutChildren (G : DAG n) (x : Fin n) : DAG n where
  edge u v := G.edge u v && (u != x)
  rank := G.rank
  edge_increases _ _ h := G.edge_increases _ _ (Bool.and_eq_true_iff.mp h).1

def replaceChildInput (G : DAG n) (x : Fin n) (assigned : Bool)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool)
    (unit : Ω) (v : Fin n) (row : Fin n → Bool) : Bool :=
  mechanism unit v (fun u => if u = x ∧ G.edge u v = true then assigned else row u)

def noAction : Setting n := fun _ => none

def action (x : Fin n) (assigned : Bool) : Setting n :=
  fun u => if u = x then some assigned else none

private theorem cut_edge (G : DAG n) (x u v : Fin n) :
    (cutChildren G x).edge u v = true ↔ G.edge u v = true ∧ u ≠ x := by
  simp [cutChildren]

private theorem treatment_value (G : DAG n)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (unit : Ω)
    (x : Fin n) (assigned : Bool) (v : Fin n) (before : G.rank v ≤ G.rank x) :
    evaluate (cutChildren G x) (replaceChildInput G x assigned mechanism) unit noAction v =
      evaluate G mechanism unit noAction v := by
  induction bound : G.rank v using Nat.strongRecOn generalizing v with
  | ind r ih =>
    rw [evaluate, evaluate]
    change mechanism unit v _ = mechanism unit v _
    apply congrArg (mechanism unit v)
    funext u
    by_cases edge : G.edge u v = true
    · have earlier := G.edge_increases _ _ edge
      have notTreatment : u ≠ x := by
        intro same
        subst u
        omega
      have kept := (cut_edge G x u v).mpr ⟨edge, notTreatment⟩
      simp only [notTreatment, false_and, ite_false, dite_eq_left kept, dite_eq_left edge]
      exact ih (G.rank u) (bound ▸ earlier) u (by omega) rfl
    · have removed : ¬ (cutChildren G x).edge u v = true := fun h => edge ((cut_edge G x u v).mp h).1
      simp [edge, removed]

private theorem outcome_value (G : DAG n)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (unit : Ω)
    (x : Fin n) (assigned : Bool) (v : Fin n) (untreated : v ≠ x) :
    evaluate (cutChildren G x) (replaceChildInput G x assigned mechanism) unit noAction v =
      evaluate G mechanism unit (action x assigned) v := by
  induction bound : G.rank v using Nat.strongRecOn generalizing v with
  | ind r ih =>
    rw [evaluate, evaluate]
    simp only [action, untreated, ite_false, noAction]
    change mechanism unit v _ = mechanism unit v _
    apply congrArg (mechanism unit v)
    funext u
    by_cases edge : G.edge u v = true
    · by_cases atTreatment : u = x
      · subst u
        simp only [true_and, edge, ite_true]
        rw [evaluate]
        simp [action]
      · have kept := (cut_edge G x u v).mpr ⟨edge, atTreatment⟩
        simp only [atTreatment, false_and, ite_false, dite_eq_left kept, dite_eq_left edge]
        exact ih (G.rank u) (bound ▸ G.edge_increases _ _ edge) u atTreatment rfl
    · have removed : ¬ (cutChildren G x).edge u v = true := fun h => edge ((cut_edge G x u v).mp h).1
      simp [edge, removed]

/-- The conditional expression in the copy model equals the probability
of the assigned outcome among units with the specified factual treatment. -/
theorem copy_conditional_eq_ett (G : DAG n)
    (mechanism : Ω → Fin n → (Fin n → Bool) → Bool) (units : List Ω) (weight : Ω → Rat)
    (x : Fin n) (assigned factual : Bool) (event : (Fin n → Bool) → Bool)
    (reads : ∀ first second, (∀ v, v ≠ x → first v = second v) → event first = event second) :
    let copy := evaluate (cutChildren G x) (replaceChildInput G x assigned mechanism)
    mass units weight (fun unit => (copy unit noAction x == factual) && event (copy unit noAction)) /
      mass units weight (fun unit => copy unit noAction x == factual) =
    mass units weight (fun unit => (evaluate G mechanism unit noAction x == factual) &&
      event (evaluate G mechanism unit (action x assigned))) /
      mass units weight (fun unit => evaluate G mechanism unit noAction x == factual) := by
  dsimp only
  have factualEq unit := treatment_value G mechanism unit x assigned x (Nat.le_refl _)
  have numerator : (fun unit =>
      (evaluate (cutChildren G x) (replaceChildInput G x assigned mechanism) unit noAction x == factual) &&
        event (evaluate (cutChildren G x) (replaceChildInput G x assigned mechanism) unit noAction)) =
      (fun unit => (evaluate G mechanism unit noAction x == factual) &&
        event (evaluate G mechanism unit (action x assigned))) := by
    funext unit
    rw [factualEq unit, reads _ _ (outcome_value G mechanism unit x assigned)]
  rw [numerator, show (fun unit =>
    evaluate (cutChildren G x) (replaceChildInput G x assigned mechanism) unit noAction x == factual) =
      (fun unit => evaluate G mechanism unit noAction x == factual) from
        funext fun unit => congrArg (· == factual) (factualEq unit)]

theorem action_consistency (G : DAG n) (mechanism : Ω → Fin n → (Fin n → Bool) → Bool)
    (unit : Ω) (x : Fin n) (assigned : Bool)
    (factual : evaluate G mechanism unit noAction x = assigned) (v : Fin n) :
    evaluate G mechanism unit (action x assigned) v = evaluate G mechanism unit noAction v := by
  induction bound : G.rank v using Nat.strongRecOn generalizing v with
  | ind r ih =>
    by_cases same : v = x
    · subst v
      rw [factual]
      rw [evaluate]
      simp [action]
    · rw [evaluate, evaluate]
      simp only [action, same, ite_false, noAction]
      apply congrArg (mechanism unit v)
      funext u
      by_cases edge : G.edge u v = true
      · rw [dite_eq_left edge, dite_eq_left edge]
        exact ih (G.rank u) (bound ▸ G.edge_increases _ _ edge) u rfl
      · simp [edge]

/-- The off-diagonal binary ETT follows from an ordinary intervention
marginal and two observed masses. The partition comes from SCM
consistency and the two factual treatment values. -/
theorem binary_ett_of_scm (G : DAG n) (mechanism : Ω → Fin n → (Fin n → Bool) → Bool)
    (units : List Ω) (weight : Ω → Rat) (x : Fin n) (assigned : Bool)
    (event : (Fin n → Bool) → Bool) :
    let actual := fun u => evaluate G mechanism u noAction x
    let intervened := fun u => event (evaluate G mechanism u (action x assigned))
    let factualEvent := fun u => event (evaluate G mechanism u noAction)
    mass units weight (fun u => intervened u && decide (actual u = !assigned)) /
        mass units weight (fun u => decide (actual u = !assigned)) =
      (mass units weight intervened -
        mass units weight (fun u => factualEvent u && decide (actual u = assigned))) /
        mass units weight (fun u => decide (actual u = !assigned)) := by
  dsimp only
  let actual := fun u => evaluate G mechanism u noAction x
  let intervened := fun u => event (evaluate G mechanism u (action x assigned))
  let factualEvent := fun u => event (evaluate G mechanism u noAction)
  have same : (fun u => intervened u && decide (actual u = assigned)) =
      (fun u => factualEvent u && decide (actual u = assigned)) := by
    funext u
    by_cases treat : actual u = assigned
    · exact congrArg (fun result => event result && decide (actual u = assigned))
        (funext (action_consistency G mechanism u x assigned treat))
    · simp [treat]
  have partition := TianPearl2003.AncestralMarginal.sum_masses_of_partition
    [assigned, !assigned] (by cases assigned <;> decide) units weight actual
    (by intro u _; cases assigned <;> cases actual u <;> simp_all) intervened
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Rat.add_zero, same] at partition
  exact FrontDoorETT.binary_ett_from_intervention _ _ _ _ partition.symm

end
end OpenCausalScience.Papers.ShpitserPearl2009.TreatmentCopy
