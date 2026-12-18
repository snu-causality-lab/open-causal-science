module
public import OpenCausalScience.Papers.TabellEtAl2026.Pruning
public import OpenCausalScience.Papers.Pearl1995.RuleTwoGraph

/-! # Extending the retained model with a common discarded law

This is the finite independent-law construction in the reverse direction
of Tabell, Tikka and Karvanen (2026), Theorem 7, Appendix A.
https://www.jmlr.org/papers/volume27/25-1140/25-1140.pdf#page=29
-/

namespace OpenCausalScience.Papers.TabellEtAl2026.IndependentExtension

open TianPearl2003.AncestralMarginal (Setting evaluate readsOnly)
open TikkaKarvanen2018.LatentSubstitution (induced)
open Pearl1995.RuleTwoGraph (Law)
open Pruning (keepSetting)

@[expose] public section

variable {n : Nat} {Ω : Type}

abbrev Row (n : Nat) := Fin n → Bool

def extendedMechanism (keep : Row n)
    (f : Ω → Fin n → Row n → Bool) (unit : Ω × Row n)
    (v : Fin n) (parents : Row n) : Bool :=
  if keep v then f unit.1 v parents else unit.2 v

/-- The extended model agrees with the reduced model at every retained
vertex under the restriction of the full intervention. -/
theorem extended_retained (G : DAG n) (keep : Row n)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (f : Ω → Fin n → Row n → Bool) (unit : Ω × Row n) (fixed : Setting n)
    (v : Fin n) (kept : keep v = true) :
    evaluate G (extendedMechanism keep f) unit fixed v =
      evaluate (induced G keep) f unit.1 (keepSetting keep fixed) v := by
  rw [← Pruning.retained_response G keep ancestral (extendedMechanism keep f) unit fixed v kept]
  induction h : G.rank v using Nat.strongRecOn generalizing v with
  | ind rank ih =>
    rw [evaluate, evaluate]
    cases hv : keepSetting keep fixed v with
    | some value => rfl
    | none =>
      simp only [extendedMechanism, kept, ↓reduceIte]
      apply congrArg (f unit.1 v)
      funext u
      by_cases arrow : (induced G keep).edge u v = true
      · rw [dite_eq_left arrow, dite_eq_left arrow]
        have uKept := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp arrow).1).2
        exact ih (G.rank u) (h ▸ (induced G keep).edge_increases u v arrow) u uKept rfl
      · rw [dite_eq_right arrow, dite_eq_right arrow]

/-- A discarded variable free in the source reads its own discarded-law
coordinate. Fixing a discarded variable does not affect retained responses. -/
theorem extended_discarded (G : DAG n) (keep : Row n)
    (f : Ω → Fin n → Row n → Bool) (unit : Ω × Row n) (fixed : Setting n)
    (v : Fin n) (removed : keep v = false) (free : fixed v = none) :
    evaluate G (extendedMechanism keep f) unit fixed v = unit.2 v := by
  rw [evaluate, free]
  simp [extendedMechanism, removed]

/-- The observed source cell factors into a retained joint event and the
common independent discarded event. The source never intervenes on a
discarded coordinate, and its conditioning event is retained. -/
theorem source_joint_product (G : DAG n) (keep : Row n)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (f : Ω → Fin n → Row n → Bool) (fixed : Setting n)
    (onlyRetained : ∀ v, keep v = false → fixed v = none)
    (old : Law Ω) (extra : Law (Row n))
    (retainedEvent discardedEvent : Row n → Bool)
    (readsKept : readsOnly retainedEvent keep)
    (readsDropped : readsOnly discardedEvent (fun v => !(keep v))) :
    (old.product extra).mass (fun unit =>
      let response := evaluate G (extendedMechanism keep f) unit fixed
      retainedEvent response && discardedEvent response) =
    old.mass (fun unit =>
      retainedEvent (evaluate (induced G keep) f unit (keepSetting keep fixed))) *
    extra.mass discardedEvent := by
  rw [← old.mass_product extra]
  apply congrArg (old.product extra).mass
  funext unit
  have kept : retainedEvent (evaluate G (extendedMechanism keep f) unit fixed) =
      retainedEvent (evaluate (induced G keep) f unit.1 (keepSetting keep fixed)) :=
    readsKept _ _ (extended_retained G keep ancestral f unit fixed)
  have discarded : discardedEvent (evaluate G (extendedMechanism keep f) unit fixed) =
      discardedEvent unit.2 := by
    apply readsDropped
    intro v removed
    have hv : keep v = false := by
      cases hv : keep v <;> simp_all
    exact extended_discarded G keep f unit fixed v hv (onlyRetained v hv)
  simp [kept, discarded]

/-- A source conditional in the extended model is its retained
conditional times the common discarded-event mass. For a probabilistic
interpretation the retained conditioning event must have positive mass. -/
theorem source_conditional_product (G : DAG n) (keep : Row n)
    (ancestral : ∀ u v, G.edge u v = true → keep v = true → keep u = true)
    (f : Ω → Fin n → Row n → Bool) (fixed : Setting n)
    (onlyRetained : ∀ v, keep v = false → fixed v = none)
    (old : Law Ω) (extra : Law (Row n))
    (retainedJoint retainedGiven discardedEvent : Row n → Bool)
    (readsJoint : readsOnly retainedJoint keep)
    (readsGiven : readsOnly retainedGiven keep)
    (readsDropped : readsOnly discardedEvent (fun v => !(keep v))) :
    let original := fun unit => evaluate G (extendedMechanism keep f) unit fixed
    let reduced := fun unit => evaluate (induced G keep) f unit (keepSetting keep fixed)
    (old.product extra).mass (fun unit => retainedJoint (original unit) &&
      discardedEvent (original unit)) /
      (old.product extra).mass (fun unit => retainedGiven (original unit)) =
    (old.mass (fun unit => retainedJoint (reduced unit)) /
      old.mass (fun unit => retainedGiven (reduced unit))) * extra.mass discardedEvent := by
  have given := source_joint_product G keep ancestral f fixed onlyRetained
    old extra retainedGiven (fun _ => true) readsGiven (by intro a b _; rfl)
  simp only [Bool.and_true, extra.mass_all, Rat.mul_one] at given
  dsimp
  rw [source_joint_product G keep ancestral f fixed onlyRetained
    old extra retainedJoint discardedEvent readsJoint readsDropped, given]
  simp only [Rat.div_def]
  rw [Rat.mul_assoc, Rat.mul_comm (extra.mass discardedEvent), ← Rat.mul_assoc]

end
end OpenCausalScience.Papers.TabellEtAl2026.IndependentExtension
