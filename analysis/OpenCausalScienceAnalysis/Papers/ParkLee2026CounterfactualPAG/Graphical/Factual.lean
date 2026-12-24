prelude
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.FiniteCounting

/-!
# Identification under conditioning on factual evidence

Root spaces and their cardinalities may differ across compatible models.
Equality of observations means equality on each full observed assignment.
The evidence is a fixed predicate on that common observation type. The
query may depend on the entire realization, including latent information.
-/

namespace Mec.CtfMec.Factual

open FiniteCounting
open scoped Classical

variable {O : Type}

/-- A pointwise binary event on a finite uniform root space. -/
structure Model (O : Type) where
  Root : Type
  sample : Enumeration Root
  observe : Root → O
  query : Root → Prop

noncomputable def atom (m : Model O) (o : O) : Rat :=
  prob m.sample (fun u => m.observe u = o)

def SameObs (m n : Model O) : Prop := ∀ o, atom m o = atom n o
def Positive (m : Model O) : Prop := ∀ o, 0 < atom m o

def evidence (Z : O → Prop) (m : Model O) (u : m.Root) : Prop := Z (m.observe u)

noncomputable def denominator (Z : O → Prop) (m : Model O) : Rat :=
  prob m.sample (evidence Z m)

noncomputable def numerator (Z : O → Prop) (m : Model O) : Rat :=
  prob m.sample (fun u => m.query u ∧ evidence Z m u)

/-- Conditioning is undefined on zero-probability evidence. -/
noncomputable def conditional (Z : O → Prop) (m : Model O) : Option Rat :=
  if 0 < denominator Z m then some (numerator Z m / denominator Z m) else none

/-- Append a factual requirement to the queried event at the same root. -/
def appendEvidence (Z : O → Prop) (m : Model O) : Model O :=
  {m with query := fun u => m.query u ∧ evidence Z m u}

theorem append_preserves (Z : O → Prop) (m : Model O) :
    SameObs (appendEvidence Z m) m ∧
    prob (appendEvidence Z m).sample (appendEvidence Z m).query = numerator Z m :=
  ⟨fun _ => rfl, rfl⟩

/-- The draws on which the factual evidence holds. -/
noncomputable def selected (Z : O → Prop) (m : Model O) : List m.Root :=
  m.sample.draws.filter (test (evidence Z m))

theorem denominator_count (Z : O → Prop) (m : Model O) :
    denominator Z m = ((selected Z m).length : Rat) / m.sample.draws.length := by
  unfold denominator prob hits selected
  rw [List.countP_eq_length_filter]

theorem numerator_count (Z : O → Prop) (m : Model O) :
    numerator Z m = ((selected Z m).countP (test m.query) : Rat) / m.sample.draws.length := by
  have h : hits m.sample (fun u => m.query u ∧ evidence Z m u) =
      (selected Z m).countP (test m.query) := by
    unfold hits selected
    rw [List.countP_filter]
    apply List.countP_congr
    intro u _
    rw [Bool.and_eq_true, test_iff, test_iff, test_iff]
  unfold numerator prob
  rw [h]

/-- Count the selected observations in one atom of the observed vector. -/
theorem selected_atom (Z : O → Prop) (m : Model O) (o : O) :
    (selected Z m).countP (test (fun u => m.observe u = o)) =
      if Z o then hits m.sample (fun u => m.observe u = o) else 0 := by
  unfold selected
  rw [List.countP_filter]
  by_cases hz : Z o
  · rw [ite_eq_left hz]
    apply List.countP_congr
    intro u _
    rw [Bool.and_eq_true, test_iff, test_iff]
    exact ⟨And.left, fun h => ⟨h, show Z (m.observe u) from h.symm ▸ hz⟩⟩
  · rw [ite_eq_right hz]
    apply List.countP_eq_zero.mpr
    intro u _ ha
    rw [Bool.and_eq_true, test_iff, test_iff] at ha
    exact hz (ha.1 ▸ ha.2)

/-- Equality of corresponding normalized counts passes to the totals,
even if the original lists have different lengths. -/
theorem totals_eq (xs : List O) (f g : O → Nat) (d e : Rat)
    (h : ∀ o, (f o : Rat) / d = (g o : Rat) / e) :
    (total xs f : Rat) / d = (total xs g : Rat) / e := by
  induction xs with
  | nil =>
    change (0 : Rat) / d = 0 / e
    rw [Rat.div_def, Rat.div_def, Rat.zero_mul, Rat.zero_mul]
  | cons o os ih =>
    change ((f o + total os f : Nat) : Rat) / d =
      ((g o + total os g : Nat) : Rat) / e
    rw [Rat.natCast_add, Rat.natCast_add, Rat.div_def, Rat.div_def, Rat.add_mul, Rat.add_mul]
    rw [← Rat.div_def, ← Rat.div_def, ← Rat.div_def, ← Rat.div_def, h o, ih]

/-- Marginalizing equality of the full observed distribution gives the
same probability for any factual evidence, including a partial assignment. -/
theorem denominator_eq (obs : Enumeration O) (Z : O → Prop) {m n : Model O}
    (same : SameObs m n) : denominator Z m = denominator Z n := by
  rw [denominator_count, denominator_count,
    ← total_counts obs (selected Z m) m.observe,
    ← total_counts obs (selected Z n) n.observe]
  apply totals_eq
  intro o
  rw [selected_atom, selected_atom]
  by_cases hz : Z o
  · rw [ite_eq_left hz, ite_eq_left hz]
    exact same o
  · rw [ite_eq_right hz, ite_eq_right hz]
    change (0 : Rat) / _ = 0 / _
    rw [Rat.div_def, Rat.div_def, Rat.zero_mul, Rat.zero_mul]

theorem denominator_positive {Z : O → Prop} {m : Model O}
    (positive : Positive m) (possible : ∃ o, Z o) : 0 < denominator Z m := by
  obtain ⟨o, ho⟩ := possible
  have witness : ∃ u, m.observe u = o := by
    apply Classical.byContradiction
    intro no
    have impossible : ∀ u, ¬ m.observe u = o := fun u h => no ⟨u, h⟩
    exact Rat.ne_of_gt (positive o) (prob_zero m.sample impossible)
  obtain ⟨u, hu⟩ := witness
  exact prob_positive m.sample ⟨u, show Z (m.observe u) from hu.symm ▸ ho⟩

/-- The ratio agrees with direct counting within the selected draws. -/
theorem conditional_count {Z : O → Prop} {m : Model O}
    (pos : 0 < denominator Z m) :
    0 < (selected Z m).length ∧
    conditional Z m = some (((selected Z m).countP (test m.query) : Rat) /
      (selected Z m).length) := by
  have len : 0 < (selected Z m).length := by
    cases eq : (selected Z m).length with
    | zero =>
      rw [denominator_count, eq, Rat.div_def] at pos
      have z : ((0 : Nat) : Rat) = 0 := rfl
      rw [z, Rat.zero_mul] at pos
      exact False.elim (Rat.lt_irrefl pos)
    | succ n => exact Nat.succ_pos n
  refine ⟨len, ?_⟩
  unfold conditional
  rw [ite_eq_left pos]
  apply congrArg some
  let q := ((selected Z m).countP (test m.query) : Rat) / (selected Z m).length
  have recover : q * denominator Z m = numerator Z m := by
    unfold q
    rw [denominator_count, numerator_count,
      Rat.div_def ((selected Z m).length : Rat) (m.sample.draws.length : Rat),
      ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr len)),
      ← Rat.div_def]
  exact (congrArg (fun a : Rat => a / denominator Z m) recover.symm).trans
    (Rat.mul_div_cancel (Rat.ne_of_gt pos))

theorem zero_evidence {Z : O → Prop} {m : Model O} (h : denominator Z m = 0) :
    numerator Z m = 0 ∧ conditional Z m = none := by
  have absent : ∀ u, ¬ evidence Z m u :=
    fun u hu => Rat.ne_of_gt (prob_positive m.sample ⟨u, hu⟩) h
  refine ⟨prob_zero m.sample (fun u q => absent u q.2), ?_⟩
  unfold conditional
  rw [h, ite_eq_right Rat.lt_irrefl]

/-- Agreement for one pair of observationally equivalent models. Only
one denominator needs to be known positive. -/
theorem pair_iff (obs : Enumeration O) {Z : O → Prop} {m n : Model O}
    (same : SameObs m n) (pos : 0 < denominator Z m) :
    conditional Z m = conditional Z n ↔ numerator Z m = numerator Z n := by
  unfold conditional
  rw [← denominator_eq obs Z same, ite_eq_left pos, ite_eq_left pos]
  constructor
  · intro h
    have eq := congrArg (fun q : Rat => q * denominator Z m) (Option.some.inj h)
    rw [Rat.div_mul_cancel (Rat.ne_of_gt pos), Rat.div_mul_cancel (Rat.ne_of_gt pos)] at eq
    exact eq
  · intro eq
    rw [eq]

/-- Identifiability relative to any fixed set of compatible models.
Each member may have a different finite root space. -/
def Identified {T : Type} (allowed : Model O → Prop) (value : Model O → T) : Prop :=
  ∀ m n, allowed m → allowed n → SameObs m n → value m = value n

theorem identified_iff (obs : Enumeration O) {Z : O → Prop} {allowed : Model O → Prop}
    (pos : ∀ m, allowed m → 0 < denominator Z m) :
    Identified allowed (conditional Z) ↔ Identified allowed (numerator Z) :=
  ⟨fun h m n hm hn same => (pair_iff obs same (pos m hm)).mp (h m n hm hn same),
   fun h m n hm hn same => (pair_iff obs same (pos m hm)).mpr (h m n hm hn same)⟩

theorem positive_identified_iff (obs : Enumeration O) {Z : O → Prop}
    {allowed : Model O → Prop} (positive : ∀ m, allowed m → Positive m)
    (possible : ∃ o, Z o) :
    Identified allowed (conditional Z) ↔ Identified allowed (numerator Z) :=
  identified_iff obs (fun m hm => denominator_positive (positive m hm) possible)

end Mec.CtfMec.Factual
