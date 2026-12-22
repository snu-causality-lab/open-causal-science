import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
Finite-table smoothing for the strict-comparison part of lem:lift.
A baseline row and a full-support row are mixed. Powers and finite sums
are represented by arithmetic expression constructors; positive log
arguments also cover finite-information comparisons.
-/

open Finset Filter Set
open scoped BigOperators Topology

noncomputable section
namespace NPAdjustment.FinitePerturbation

def mix (ε base positive : ℝ) : ℝ := (1 - ε) * base + ε * positive

theorem mixed_row_normalized {α : Type*} [Fintype α] (b r : α → ℝ)
    (hb : ∑ x, b x = 1) (hr : ∑ x, r x = 1) (ε : ℝ) :
    ∑ x, mix ε (b x) (r x) = 1 := by
  simp only [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hb, hr, mul_one]
  ring

theorem mixed_cell_positive {ε b r : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1)
    (hb : 0 ≤ b) (hr : 0 < r) : 0 < mix ε b r :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hε') hb) (mul_pos hε hr)

variable {Node Cell : Type*}

/-- A full joint cell, where each row entry is evaluated at the
node's parent values and its value in that cell. -/
def jointMass (nodes : Finset Node) (base full : Node → Cell → ℝ) (ε : ℝ) (c : Cell) : ℝ :=
  ∏ a ∈ nodes, mix ε (base a c) (full a c)

theorem jointMass_zero (nodes : Finset Node) (base full : Node → Cell → ℝ) (c : Cell) :
    jointMass nodes base full 0 c = ∏ a ∈ nodes, base a c := by
  simp [jointMass, mix]

theorem jointMass_positive (nodes : Finset Node) (base full : Node → Cell → ℝ)
    (hb : ∀ a ∈ nodes, ∀ c, 0 ≤ base a c) (hf : ∀ a ∈ nodes, ∀ c, 0 < full a c)
    (c : Cell) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1) :
    0 < jointMass nodes base full ε c :=
  Finset.prod_pos fun a ha => mixed_cell_positive hε hε' (hb a ha c) (hf a ha c)

theorem continuous_jointMass (nodes : Finset Node) (base full : Node → Cell → ℝ) (c : Cell) :
    Continuous (fun ε => jointMass nodes base full ε c) := by
  unfold jointMass
  apply continuous_finsetProd
  intro a _
  unfold mix
  exact ((continuous_const.sub continuous_id).mul continuous_const).add
    (continuous_id.mul continuous_const)

inductive Expr (Cell : Type*) where
  | constant (r : ℝ)
  | mass (c : Cell)
  | add (l r : Expr Cell)
  | sub (l r : Expr Cell)
  | mul (l r : Expr Cell)
  | div (l r : Expr Cell)
  | log (e : Expr Cell)

def Expr.eval (w : Cell → ℝ) : Expr Cell → ℝ
  | .constant r => r
  | .mass c => w c
  | .add l r => l.eval w + r.eval w
  | .sub l r => l.eval w - r.eval w
  | .mul l r => l.eval w * r.eval w
  | .div l r => l.eval w / r.eval w
  | .log e => Real.log (e.eval w)

/-- Denominators are nonzero and logarithm arguments are positive
at the model being perturbed. -/
def Expr.regularAt (w : Cell → ℝ) : Expr Cell → Prop
  | .constant _ => True
  | .mass _ => True
  | .add l r | .sub l r | .mul l r => l.regularAt w ∧ r.regularAt w
  | .div l r => l.regularAt w ∧ r.regularAt w ∧ r.eval w ≠ 0
  | .log e => e.regularAt w ∧ 0 < e.eval w

def Expr.sum : List (Expr Cell) → Expr Cell
  | [] => .constant 0
  | e :: es => .add e (Expr.sum es)

theorem Expr.sum_regularAt (w : Cell → ℝ) (es : List (Expr Cell))
    (hr : ∀ e ∈ es, e.regularAt w) : (Expr.sum es).regularAt w := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    exact ⟨hr e (List.mem_cons_self), ih fun e' he' => hr e' (List.mem_cons_of_mem _ he')⟩

theorem Expr.continuousAt_eval (w : ℝ → Cell → ℝ) (t : ℝ)
    (hw : ∀ c, ContinuousAt (fun ε => w ε c) t) (e : Expr Cell)
    (hr : e.regularAt (w t)) : ContinuousAt (fun ε => e.eval (w ε)) t := by
  induction e with
  | constant => exact continuousAt_const
  | mass c => exact hw c
  | add _ _ hl hR => exact (hl hr.1).add (hR hr.2)
  | sub _ _ hl hR => exact (hl hr.1).sub (hR hr.2)
  | mul _ _ hl hR => exact (hl hr.1).mul (hR hr.2)
  | div _ _ hl hR => exact (hl hr.1).div (hR hr.2.1) hr.2.2
  | log f he =>
    have hLog : ContinuousAt Real.log (f.eval (w t)) := Real.continuousAt_log (ne_of_gt hr.2)
    exact ContinuousAt.comp' (f := fun ε : ℝ => f.eval (w ε)) (x := t) hLog (he hr.1)

/-- One small positive mixing parameter keeps every supplied strict
comparison, giving positive full joint cells at the same time. -/
theorem simultaneous_strict_comparisons (nodes : Finset Node) (base full : Node → Cell → ℝ)
    (hb : ∀ a ∈ nodes, ∀ c, 0 ≤ base a c) (hf : ∀ a ∈ nodes, ∀ c, 0 < full a c)
    (cmp : Finset (Expr Cell × Expr Cell))
    (hcmp : ∀ t ∈ cmp,
      t.1.regularAt (jointMass nodes base full 0) ∧
      t.2.regularAt (jointMass nodes base full 0) ∧
      t.1.eval (jointMass nodes base full 0) < t.2.eval (jointMass nodes base full 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (∀ c, 0 < jointMass nodes base full ε c) ∧
      ∀ t ∈ cmp, t.1.eval (jointMass nodes base full ε) < t.2.eval (jointMass nodes base full ε) := by
  let w := jointMass nodes base full
  have hc : ∀ c, ContinuousAt (fun ε => w ε c) 0 :=
    fun c => (continuous_jointMass nodes base full c).continuousAt
  have hNear : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ t ∈ cmp, t.1.eval (w ε) < t.2.eval (w ε) := by
    apply (eventually_all_finset cmp).2
    intro t ht
    obtain ⟨hl, hr, hlt⟩ := hcmp t ht
    have hLeft := Expr.continuousAt_eval w 0 hc t.1 hl
    have hRight := Expr.continuousAt_eval w 0 hc t.2 hr
    have hSign : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < t.2.eval (w ε) - t.1.eval (w ε) :=
      (hRight.sub hLeft).tendsto.eventually (lt_mem_nhds (sub_pos.mpr hlt))
    exact hSign.mono fun ε h => sub_pos.mp h
  have hLt : ∀ᶠ ε in 𝓝 (0 : ℝ), ε < 1 := gt_mem_nhds zero_lt_one
  have hGt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hε', hs⟩ :=
    (hGt.and ((hLt.and hNear).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨ε, hε, hε', fun c => jointMass_positive nodes base full hb hf c hε hε'.le, hs⟩

end NPAdjustment.FinitePerturbation

#print axioms NPAdjustment.FinitePerturbation.mixed_row_normalized
#print axioms NPAdjustment.FinitePerturbation.jointMass_positive
#print axioms NPAdjustment.FinitePerturbation.Expr.continuousAt_eval
#print axioms NPAdjustment.FinitePerturbation.simultaneous_strict_comparisons
