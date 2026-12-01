module
public import OpenCausalScience.Graph.Moralization
public import OpenCausalScience.Papers.HenckelEtAl2022.DAGOSet
public import OpenCausalScience.Papers.RotnitzkySmucler2020.EfficientAdjustment
public import OpenCausalScience.Probability.FiniteGraphoid

/-! # The graphical premises of the adjustment comparison

Rotnitzky and Smucler (2020), Theorem 6, equations (9)–(10), and their use
with the O-set in Theorem 7.
<https://jmlr.org/papers/v21/19-1026.html>
-/

namespace OpenCausalScience.Papers.RotnitzkySmucler2020.DAGComparison

@[expose] public section

open OpenCausalScience.Probability FiniteLaw CI
open OpenCausalScience.Moralization
open OpenCausalScience.Papers.KimEtAl2026.BayesBallCorrectness
open OpenCausalScience.Papers.RotnitzkySmucler2020.EfficientAdjustment

local infixr:60 " ∩ₑ " => andEvent

variable {n : Nat}

/-- D-separation of the two blocks by the third block. -/
def DSeparated (graph : DAG n) (X Y Z : Mask n) : Prop :=
  ¬ Query.DConnection ⟨X, Y, Conditioning.ofPredicate graph Z⟩

/-- The global Markov condition for the law on the DAG's coordinate blocks. -/
def Markov (graph : DAG n) (law : FiniteLaw (Fin n → Rat)) : Prop :=
  ∀ X Y Z, Disjoint3 X Y Z → DSeparated graph X Y Z → law.setIndependence X Y Z

private theorem test_congr {Ω : Type} {e f g : Ω → Bool}
    (agree : ∀ u, e u = true → f u = g u) : e ∩ₑ f = e ∩ₑ g := by
  funext u
  cases he : e u
  · simp [andEvent, he]
  · simp [andEvent, he, agree u he]

private theorem add_conditioned_coordinates {A : Type} (law : FiniteLaw (Fin n → Rat))
    (x : (Fin n → Rat) → A) (Y Z : Mask n) (z : Block Z Rat) (event : (Fin n → Rat) → Bool)
    (known : ∀ u, event u = true → project Z u = z)
    (ci : law.IndependentAt x (project (diff Y Z)) event) :
    law.IndependentAt x (project Y) event := by
  intro f g
  let encode (d : Block (diff Y Z) Rat) : Block Y Rat := fun v =>
    if hv : Z v.val = true then z ⟨v.val, hv⟩
    else d ⟨v.val, by simp [diff, v.property, hv]⟩
  have reconstruct (u : Fin n → Rat) (hu : event u = true) :
      encode (project (diff Y Z) u) = project Y u := by
    funext v
    by_cases hv : Z v.val = true
    · simpa only [encode, dite_eq_left hv, project] using
        (congrFun (known u hu) ⟨v.val, hv⟩).symm
    · simp only [encode, dite_eq_right hv, project]
  have replace : event ∩ₑ ((g ∘ encode) ∘ project (diff Y Z)) = event ∩ₑ (g ∘ project Y) :=
    test_congr fun u hu => congrArg g (reconstruct u hu)
  have eq := ci f (g ∘ encode)
  change law.mass (event ∩ₑ (f ∘ x) ∩ₑ ((g ∘ encode) ∘ project (diff Y Z))) * law.mass event =
    law.mass (event ∩ₑ (f ∘ x)) * law.mass (event ∩ₑ ((g ∘ encode) ∘ project (diff Y Z))) at eq
  rw [and_event_left_comm event (f ∘ x), replace, and_event_left_comm (f ∘ x) event] at eq
  exact eq

private theorem condition_on_pair {A B : Type} (law : FiniteLaw (Fin n → Rat))
    (x : (Fin n → Rat) → A) (y : (Fin n → Rat) → B) (S T : Mask n) :
    open Classical in
    law.IndependentGiven x y (project (union S T)) →
      law.IndependentGiven x y (fun u => (project S u, project T u)) := by
  classical
  intro h c
  let pair := fun u : Fin n → Rat => (project S u, project T u)
  change law.IndependentAt x y (valueEvent pair c)
  by_cases supported : ∃ u, pair u = c
  · obtain ⟨u, hu⟩ := supported
    have eq : valueEvent pair c = valueEvent (project (union S T)) (project (union S T) u) := by
      funext v
      apply Bool.eq_iff_iff.mpr
      simp only [valueEvent, decide_eq_true_eq, ← hu, pair, Prod.mk.injEq]
      constructor
      · rintro ⟨hs, ht⟩
        funext w
        rcases Bool.or_eq_true_iff.mp w.property with ws | wt
        · exact congrFun hs ⟨w.val, ws⟩
        · exact congrFun ht ⟨w.val, wt⟩
      · intro eq
        constructor
        · exact congrArg (restrictBlock (subset_union_left S T)) eq
        · exact congrArg (restrictBlock (subset_union_right S T)) eq
    rw [eq]
    exact h _
  · have eq : valueEvent pair c = fun _ => false := by
      funext u
      apply Bool.eq_false_iff.mpr
      intro hu
      exact supported ⟨u, of_decide_eq_true hu⟩
    rw [eq]
    intro f g
    rfl

/-- Theorem 6 with its two d-separation premises and the global Markov condition.
The full blocks may overlap because common covariates are already fixed in each relevant stratum. -/
theorem comparison_variance_le (graph : DAG n) (law : FiniteLaw (Fin n → Rat))
    (treatment b g : Mask n) (outcome : Fin n) (levels : List (Block treatment Rat))
    (coef : Block treatment Rat → Rat) (markov : Markov graph law)
    (tb : Disjoint treatment b) (tg : Disjoint treatment g)
    (yt : treatment outcome = false) (yb : b outcome = false) (yg : g outcome = false)
    (precision : DSeparated graph treatment (diff g b) b)
    (overadjustment : DSeparated graph (single outcome) (diff b g) (union treatment g)) :
    open Classical in
    Overlap law (project treatment) (fun u => (project b u, project g u)) levels →
      adjustmentVariance law (project treatment) (fun u => u outcome) (project g) levels coef ≤
        adjustmentVariance law (project treatment) (fun u => u outcome) (project b) levels coef := by
  classical
  intro overlap
  have dp : Disjoint3 treatment (diff g b) b :=
    ⟨tg.restrict_right (subset_diff_left _ _), tb, disjoint_diff_right _ _⟩
  have oc : Disjoint (single outcome) (union treatment g) := by
    intro v hv
    have eq : v = outcome := by simpa [single] using hv
    simp [union, eq, yt, yg]
  have ob : Disjoint (single outcome) (diff b g) := by
    intro v hv
    have eq : v = outcome := by simpa [single] using hv
    simp [diff, eq, yb]
  have bc : Disjoint (diff b g) (union treatment g) := by
    intro v hv
    have ht := tb.symm v ((Bool.and_eq_true_iff.mp hv).1)
    have hg := disjoint_diff_right b g v hv
    simp [union, ht, hg]
  have pt := markov _ _ _ dp precision
  have pi : law.IndependentGiven (project treatment) (project g) (project b) := by
    intro c
    exact add_conditioned_coordinates law (project treatment) g b c (valueEvent (project b) c)
      (fun _ h => of_decide_eq_true h) (pt c)
  have ol := markov _ _ _ ⟨ob, oc, bc⟩ overadjustment
  have op := condition_on_pair law (project (single outcome)) (project (diff b g)) treatment g ol
  have cm : law.IndependentGiven (project (single outcome)) (project b)
      (fun u => (project treatment u, project g u)) := by
    intro c
    let e := valueEvent (fun u => (project treatment u, project g u)) c
    exact add_conditioned_coordinates law (project (single outcome)) b g c.2 e
      (fun _ h => congrArg Prod.snd (of_decide_eq_true h)) (op c)
  have oy : law.IndependentGiven (fun u => u outcome) (project b)
      (fun u => (project treatment u, project g u)) :=
    cm.map_left (fun v => v ⟨outcome, by simp [single]⟩)
  exact EfficientAdjustment.comparison_variance_le law _ _ _ _ levels coef pi oy overlap

/-- The existing graph-theoretic O-set, expressed as a mask for block projection. -/
noncomputable def oSetMask (graph : DAG n) (treatment : Mask n) (outcome : Fin n) : Mask n :=
  open Classical in
  fun v => decide (HenckelEtAl2022.DAGOSet.OSet graph treatment (single outcome) v)

/-- Specialize the comparison to the Henckel–Perković–Maathuis O-set when its
comparison separations hold. -/
theorem o_set_variance_le (graph : DAG n) (law : FiniteLaw (Fin n → Rat))
    (treatment b : Mask n) (outcome : Fin n) (levels : List (Block treatment Rat))
    (coef : Block treatment Rat → Rat) (markov : Markov graph law)
    (tb : Disjoint treatment b) (yt : treatment outcome = false) (yb : b outcome = false)
    (precision : DSeparated graph treatment (diff (oSetMask graph treatment outcome) b) b)
    (overadjustment : DSeparated graph (single outcome) (diff b (oSetMask graph treatment outcome))
      (union treatment (oSetMask graph treatment outcome))) :
    open Classical in
    Overlap law (project treatment) (fun u => (project b u, project (oSetMask graph treatment outcome) u)) levels →
      adjustmentVariance law (project treatment) (fun u => u outcome) (project (oSetMask graph treatment outcome)) levels coef ≤
        adjustmentVariance law (project treatment) (fun u => u outcome) (project b) levels coef := by
  classical
  have avoids : Disjoint treatment (oSetMask graph treatment outcome) := by
    intro v ht
    apply Bool.eq_false_iff.mpr
    intro member
    have os : HenckelEtAl2022.DAGOSet.OSet graph treatment (single outcome) v := of_decide_eq_true member
    exact os.2 (.inl ht)
  have outside : oSetMask graph treatment outcome outcome = false := by
    apply Bool.eq_false_iff.mpr
    intro member
    have os : HenckelEtAl2022.DAGOSet.OSet graph treatment (single outcome) outcome :=
      of_decide_eq_true member
    obtain ⟨⟨c, causal, edge⟩, _⟩ := os
    obtain ⟨v, isOutcome, suffix⟩ := causal.2.2
    have eq : v = outcome := by simpa [single] using isOutcome
    subst v
    have first := graph.edge_increases outcome c edge
    rcases suffix with rfl | path
    · exact Nat.lt_irrefl _ first
    · exact Nat.lt_irrefl _ (Nat.lt_trans first (graph.rank_lt_of_directedWalk path.to_walk))
  exact comparison_variance_le graph law treatment b _ outcome levels coef markov tb avoids yt yb
    outside precision overadjustment

end

end OpenCausalScience.Papers.RotnitzkySmucler2020.DAGComparison
