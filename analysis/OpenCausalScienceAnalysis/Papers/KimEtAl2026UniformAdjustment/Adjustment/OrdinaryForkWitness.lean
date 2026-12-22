import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.RestrictedBackdoorProjection

/-!
The hidden-ancestor presentation of ordinary projected bidirected edges
agrees with a simple latent-only fork. Choose a highest ranked common hidden
ancestor. No node after that apex can be on both arms.
-/

namespace NPAdjustment.OrdinaryForkWitness

open CtfLean.BowDownward
open NPAdjustment.RestrictedBackdoorProjection

variable {V : Type} {e : Rel V} {obs : V → Prop}

/-- An arm omits its start from the vertex list and includes its final node. -/
inductive Arm (e : Rel V) (obs : V → Prop) : V → V → List V → Prop
  | here (x : V) : Arm e obs x x []
  | next {x p z : V} {rest : List V} : ¬ obs x → e x p → Arm e obs p z rest →
      Arm e obs x z (p :: rest)

theorem Arm.hiddenTail {s z : V} {xs : List V} (path : Arm e obs s z xs) :
    HiddenTail e obs s z := by
  induction path with
  | here => exact .here _
  | next hidden edge _ ih => exact .prepend hidden edge ih

private theorem tail_rank {x z : V} (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q) (h : HiddenTail e obs x z) :
    rank x ≤ rank z := by
  induction h with
  | here => exact Nat.le_refl _
  | prepend _ edge _ ih => exact Nat.le_trans (Nat.le_of_lt (ranked edge)) ih

private theorem tail_to_arm {s z : V} (tail : HiddenTail e obs s z) :
    ∃ xs, Arm e obs s z xs := by
  induction tail with
  | here => exact ⟨[], .here _⟩
  | prepend hidden edge _ ih =>
      obtain ⟨rest, found⟩ := ih
      exact ⟨_ :: rest, .next hidden edge found⟩

private theorem tail_from_visible {x z : V} (hx : obs x) (tail : HiddenTail e obs x z) : x = z := by
  cases tail with
  | here => rfl
  | prepend hidden _ _ => exact (hidden hx).elim

private theorem arm_member {s z v : V} {xs : List V} (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q)
    (arm : Arm e obs s z xs) (h : v ∈ xs) :
    HiddenTail e obs v z ∧ rank s < rank v := by
  induction arm with
  | here => exact (List.not_mem_nil h).elim
  | next _ edge after ih =>
      rcases List.mem_cons.mp h with rfl | remains
      · exact ⟨after.hiddenTail, ranked edge⟩
      · obtain ⟨tail, deeper⟩ := ih remains
        exact ⟨tail, Nat.lt_trans (ranked edge) deeper⟩

private theorem arm_simple {s z : V} {xs : List V} (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q)
    (arm : Arm e obs s z xs) : (s :: xs).Nodup := by
  induction arm with
  | here => simp
  | next hidden edge after ih =>
      exact List.nodup_cons.mpr
        ⟨fun h => Nat.lt_irrefl _ (arm_member rank ranked (.next hidden edge after) h).2, ih⟩

private theorem highest (rank : V → Nat) (ok : V → Prop)
    (nonempty : ∃ a, ok a) (bound : Nat) (bounded : ∀ a, ok a → rank a ≤ bound) :
    ∃ a, ok a ∧ ∀ b, ok b → rank b ≤ rank a := by
  induction bound with
  | zero =>
      obtain ⟨a, ha⟩ := nonempty
      exact ⟨a, ha, fun b hb => Nat.le_trans (bounded b hb) (Nat.zero_le _)⟩
  | succ n ih =>
      classical
      by_cases exactBound : ∃ a, ok a ∧ rank a = n + 1
      · obtain ⟨a, okA, equal⟩ := exactBound
        exact ⟨a, okA, fun b hb => equal.symm ▸ bounded b hb⟩
      · apply ih
        intro a ha
        have hdiff : rank a ≠ n+1 := fun eq => exactBound ⟨a, ha, eq⟩
        exact Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (bounded a ha) hdiff)

def SimpleFork (e : Rel V) (obs : V → Prop) (x z : V) : Prop :=
  obs x ∧ obs z ∧ x ≠ z ∧
    ∃ s left right, ¬ obs s ∧ Arm e obs s x left ∧ Arm e obs s z right ∧
      (s :: left).Nodup ∧ (s :: right).Nodup ∧ (∀ p ∈ left, p ∉ right)

theorem projected_bidirected_iff_simple_fork (rank : V → Nat)
    (ranked : ∀ {p q}, e p q → rank p < rank q) (x z : V) :
    ProjBidirected e obs x z ↔ SimpleFork e obs x z := by
  constructor
  · rintro ⟨hx, hz, different, original, hidden, ox, oz⟩
    let common (v : V) := ¬ obs v ∧ HiddenTail e obs v x ∧ HiddenTail e obs v z
    have bounded (v : V) (h : common v) : rank v ≤ rank x := tail_rank rank ranked h.2.1
    obtain ⟨s, atS, maximal⟩ := highest rank common ⟨original, hidden, ox, oz⟩ (rank x) bounded
    obtain ⟨left, pathL⟩ := tail_to_arm atS.2.1
    obtain ⟨right, pathR⟩ := tail_to_arm atS.2.2
    refine ⟨hx, hz, different, s, left, right, atS.1, pathL, pathR,
      arm_simple rank ranked pathL, arm_simple rank ranked pathR, ?_⟩
    intro p inL inR
    obtain ⟨leftTail, progressed⟩ := arm_member rank ranked pathL inL
    have rightTail := (arm_member rank ranked pathR inR).1
    have hp : ¬ obs p := fun seen =>
      different ((tail_from_visible seen leftTail).symm.trans (tail_from_visible seen rightTail))
    exact (Nat.not_lt_of_ge (maximal p ⟨hp, leftTail, rightTail⟩)) progressed
  · rintro ⟨hx, hz, different, s, _, _, hidden, left, right, _, _, _⟩
    exact ⟨hx, hz, different, s, hidden, left.hiddenTail, right.hiddenTail⟩

#print axioms projected_bidirected_iff_simple_fork

end NPAdjustment.OrdinaryForkWitness
