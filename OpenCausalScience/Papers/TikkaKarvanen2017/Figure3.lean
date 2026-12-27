module
public import OpenCausalScience.Graph.DSeparation

/-! # Eliminating `Y` in Figure 3 of Tikka and Karvanen (2017)

Section 5 inserts `P(w | z, y) / P(w | z)` inside the sum over `y`.
Fix `w` and `x`. The Lean statements use finite rational table entries and
make the support and chain rule assumptions explicit. -/

namespace OpenCausalScience.Papers.TikkaKarvanen2017.Figure3

public section

/-- Figure 3 on `Y, Z, W, X` in that order. The second graph also has `Y → W`. -/
def figureGraph (addYToW : Bool) : DAG 4 where
  edge u v :=
    (u == 0 && (v == 1 || v == 3 || (addYToW && v == 2))) ||
    (u == 1 && (v == 2 || v == 3)) || (u == 2 && v == 3)
  rank := Fin.val
  edge_increases := by cases addYToW <;> decide

/-- `W` is d-separated from `Y` given `Z` in Figure 3. -/
theorem treatment_separated_from_y :
    (figureGraph false).dSeparated 2 0 [1] = some true := by
  decide +kernel

/-- No subset of the other vertices d-separates `W` and `Z` in Figure 3. -/
theorem treatment_connected_to_z :
    ([[], [0], [3], [0, 3]] : List (List (Fin 4))).all
      (fun given => (figureGraph false).dSeparated 2 1 given == some false) = true := by
  decide +kernel

/-- Adding the edge `Y → W` invalidates the separation used in the rewrite. -/
theorem added_edge_connects_treatment_to_y :
    (figureGraph true).dSeparated 2 0 [1] = some false := by
  decide +kernel

private theorem sum_mul {Y : Type} (ys : List Y) (a : Y → Rat) (q : Rat) :
    (ys.map fun y => a y * q).sum = (ys.map a).sum * q := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp [ih, Rat.add_mul]

private theorem sum_zeros {Y : Type} (ys : List Y) :
    (ys.map fun _ => (0 : Rat)).sum = 0 := by
  induction ys with
  | nil => rfl
  | cons _ _ ih => simp [ih, Rat.zero_add]

/-- Inserting the treatment factor preserves the stratum contribution when the
factor equals `P(w | z)` on the support of `P(y)P(z | y)`. -/
theorem insert_treatment_factor {Y : Type} (ys : List Y)
    (pYZ pWGivenYZ pXGivenWYZ : Y → Rat) (pWGivenZ : Rat)
    (overlap : pWGivenZ ≠ 0)
    (independent : ∀ y ∈ ys, pYZ y ≠ 0 → pWGivenYZ y = pWGivenZ) :
    (ys.map fun y => pYZ y * pXGivenWYZ y).sum =
      (ys.map fun y => pYZ y * pWGivenYZ y * pXGivenWYZ y).sum / pWGivenZ := by
  have factor : (ys.map fun y => pYZ y * pWGivenYZ y * pXGivenWYZ y) =
      ys.map (fun y => (pYZ y * pXGivenWYZ y) * pWGivenZ) := by
    apply List.map_congr_left
    intro y member
    by_cases absent : pYZ y = 0
    · simp [absent]
    · rw [independent y member absent, Rat.mul_assoc, Rat.mul_comm pWGivenZ, ← Rat.mul_assoc]
  rw [factor, sum_mul, Rat.mul_div_cancel overlap]

/-- Sum out `Y` after inserting the treatment factor. The input rows are
columnwise in `z`. A zero-mass `z` is permitted if each corresponding
`P(y)P(z | y)` cell vanishes. Positive-mass strata require treatment overlap. -/
theorem eliminate_y {Y Z : Type} (ys : List Y) (zs : List Z)
    (pYZ pWGivenYZ pXGivenWYZ : Z → Y → Rat) (pZ pWGivenZ pXGivenWZ : Z → Rat)
    (support : ∀ z ∈ zs, pZ z = 0 → ∀ y ∈ ys, pYZ z y = 0)
    (overlap : ∀ z ∈ zs, pZ z ≠ 0 → pWGivenZ z ≠ 0)
    (independent : ∀ z ∈ zs, ∀ y ∈ ys, pYZ z y ≠ 0 → pWGivenYZ z y = pWGivenZ z)
    (chainRule : ∀ z ∈ zs,
      (ys.map fun y => pYZ z y * pWGivenYZ z y * pXGivenWYZ z y).sum =
        pZ z * pXGivenWZ z * pWGivenZ z) :
    (zs.map fun z => (ys.map fun y => pYZ z y * pXGivenWYZ z y).sum).sum =
      (zs.map fun z => pZ z * pXGivenWZ z).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro z member
  by_cases absent : pZ z = 0
  · have zeroCells : (ys.map fun y => pYZ z y * pXGivenWYZ z y) =
        ys.map (fun _ => (0 : Rat)) := by
      apply List.map_congr_left
      intro y inside
      simp [support z member absent y inside]
    rw [zeroCells, sum_zeros, absent, Rat.zero_mul]
  · have nonzero := overlap z member absent
    rw [insert_treatment_factor ys (pYZ z) (pWGivenYZ z) (pXGivenWYZ z) (pWGivenZ z)
      nonzero (independent z member), chainRule z member, Rat.mul_div_cancel nonzero]

private def states : List Bool := [false, true]

private def source (z y : Bool) : Rat :=
  if z == y then 3 / 8 else 1 / 8

private def outcome (y : Bool) : Rat :=
  if y then 3 / 4 else 1 / 4

/-- The intervention formula for a positive binary source and outcome table. -/
def binaryOriginal : Rat :=
  (states.map fun z => (states.map fun y => source z y * outcome y).sum).sum

/-- The proposed reduction calculated from the observational conditional. -/
def binaryAdjustment (treatment : Bool → Bool → Rat) : Rat :=
  (states.map fun z =>
    (states.map (source z)).sum *
      ((states.map fun y => source z y * treatment z y * outcome y).sum /
        (states.map fun y => source z y * treatment z y).sum)).sum

/-- The same positive binary law has effect `1/2` before and after the rewrite.
The observational conditional is computed from the joint weights. -/
theorem positive_binary_example :
    binaryOriginal = 1 / 2 ∧ binaryAdjustment (fun z _ => if z then 2 / 3 else 1 / 3) = 1 / 2 := by
  decide +kernel

/-- If `Y` is also a parent of `W`, the original effect can remain `1/2`
while the proposed reduced expression is `3/5`. Both treatment strata have
overlap. -/
theorem dependent_treatment_example :
    binaryOriginal = 1 / 2 ∧ binaryAdjustment (fun _ y => if y then 3 / 4 else 1 / 4) = 3 / 5 := by
  decide +kernel

end

end OpenCausalScience.Papers.TikkaKarvanen2017.Figure3
