prelude
import Init.Core
import Init.NotationExtra
import Init.TacticsExtra
import Init.RCases
import Init.ByCases

/-!
# Random response tables and repeated entries

For a fixed candidate observation a, exchange each table's default row
with the row selected by a. This permutes the *input* table draws.
Repeating an entry is generally many-to-one and is done after the exchange.
The proof works pointwise without finiteness or a probability library.
-/

namespace Mec.CtfMec.RandomTables

def swapRow {A : Type} [DecidableEq A] (d r x : A) : A :=
  if x = d then r else if x = r then d else x

theorem swap_default {A : Type} [DecidableEq A] (d r : A) :
    swapRow d r d = r := ite_eq_left rfl

theorem swap_selected {A : Type} [DecidableEq A] (d r : A) :
    swapRow d r r = d := by
  by_cases e : r = d
  · subst r; exact swap_default d d
  unfold swapRow
  rw [ite_eq_right e, ite_eq_left rfl]

theorem swap_twice {A : Type} [DecidableEq A] (d r x : A) :
    swapRow d r (swapRow d r x) = x := by
  by_cases hd : x = d
  · subst x; rw [swap_default, swap_selected]
  by_cases hr : x = r
  · subst x; rw [swap_selected, swap_default]
  have fixed : swapRow d r x = x := by
    unfold swapRow
    rw [ite_eq_right hd, ite_eq_right hr]
  rw [fixed, fixed]

variable {V : Type} {R D : V → Type}

abbrev Values (D : V → Type) := ∀ v, D v
abbrev Tables (R D : V → Type) := ∀ v, R v → D v
abbrev ParentRow (R D : V → Type) := ∀ v, Values D → R v

def Solves (r : ParentRow R D) (t : Tables R D) (a : Values D) : Prop :=
  ∀ v, t v (r v a) = a v

def constant (a : Values D) : Tables R D := fun v _ => a v

def repeated (d : Values R) (t : Tables R D) : Tables R D :=
  fun v _ => t v (d v)

/-- Every observation has a deterministic witness in both models. -/
theorem observation_possible (d : Values R) (r : ParentRow R D) (a : Values D) :
    ∃ t, Solves r t a ∧ Solves r (repeated d t) a :=
  ⟨constant a, fun _ => rfl, fun _ => rfl⟩

/-- A repeated table has exactly the assignment of its default entries. -/
theorem repeated_solves_iff (d : Values R) (r : ParentRow R D)
    (a : Values D) (t : Tables R D) :
    Solves r (repeated d t) a ↔ ∀ v, t v (d v) = a v := Iff.rfl

section Exchange

variable [∀ v, DecidableEq (R v)]

def exchange (d : Values R) (r : ParentRow R D) (a : Values D) (t : Tables R D) :
    Tables R D :=
  fun v x => t v (swapRow (d v) (r v a) x)

theorem exchange_twice (d : Values R) (r : ParentRow R D) (a : Values D)
    (t : Tables R D) : exchange d r a (exchange d r a t) = t := by
  apply funext
  intro v
  apply funext
  intro x
  exact congrArg (t v) (swap_twice (d v) (r v a) x)

theorem solves_iff (d : Values R) (r : ParentRow R D) (a : Values D) (t : Tables R D) :
    Solves r t a ↔ Solves r (repeated d (exchange d r a t)) a := by
  have e (v : V) : repeated d (exchange d r a t) v (r v a) = t v (r v a) :=
    congrArg (t v) (swap_default (d v) (r v a))
  exact ⟨fun h v => (e v).trans (h v), fun h v => (e v).symm.trans (h v)⟩

/-- For this fixed a, the permutation is injective, surjective, and carries
membership of one observational cell exactly to membership of the other. -/
theorem cell_bijection (d : Values R) (r : ParentRow R D) (a : Values D) :
    (∀ s t, exchange d r a s = exchange d r a t → s = t) ∧
    (∀ t, ∃ s, exchange d r a s = t) ∧
    (∀ t, Solves r t a ↔ Solves r (repeated d (exchange d r a t)) a) := by
  refine ⟨?_, fun t => ⟨exchange d r a t, exchange_twice d r a t⟩, solves_iff d r a⟩
  intro s t h
  exact (exchange_twice d r a s).symm.trans
    ((congrArg (exchange d r a) h).trans (exchange_twice d r a t))

end Exchange

/-- A response requirement may use a row depending on the entire table
draw. This allows inner responses to choose the inputs of an outer one. -/
theorem common_values {K : Type} (a : Values D) (target : K → V)
    (readRow : ∀ k, Tables R D → R (target k)) :
    ∃ t : Tables R D, ∀ k, t (target k) (readRow k t) = a (target k) :=
  ⟨constant a, fun _ => rfl⟩

/-- The necessary consequence of two distinct requirements for the same
non-intervened variable. Other event requirements can further restrict t. -/
def Demands (E : Tables R D → Prop) (v : V) (x y : D v) : Prop :=
  ∀ t, E t → ∃ p q, t v p = x ∧ t v q = y

theorem distinct_rows {E : Tables R D → Prop} {v : V} {x y : D v}
    (different : x ≠ y) (needs : Demands E v x y) (feasible : ∃ t, E t) :
    ∃ t, E t ∧ ∃ p q, p ≠ q ∧ t v p = x ∧ t v q = y := by
  obtain ⟨t, h⟩ := feasible
  obtain ⟨p, q, hp, hq⟩ := needs t h
  refine ⟨t, h, p, q, ?_, hp, hq⟩
  intro eq
  exact different (hp.symm.trans ((congrArg (t v) eq).trans hq))

/-- When only two prescribed, different rows matter, one can construct
the table from any default output vector. -/
theorem realize_two_rows [DecidableEq V] [∀ v, DecidableEq (R v)]
    (a : Values D) (v : V) (p q : R v) (ne : p ≠ q) (x y : D v) :
    ∃ t : Tables R D, t v p = x ∧ t v q = y := by
  let row : R v → D v := fun z => if z = p then x else y
  let t : Tables R D := fun w => if h : w = v then h.symm ▸ row else fun _ => a w
  have eq : t v = row := by
    unfold t
    rw [dite_eq_left rfl]
  refine ⟨t, ?_, ?_⟩
  · rw [eq]; exact ite_eq_left rfl
  · rw [eq]; exact ite_eq_right (Ne.symm ne)

theorem repeated_impossible (d : Values R) {E : Tables R D → Prop}
    {v : V} {x y : D v} (different : x ≠ y) (needs : Demands E v x y) :
    ∀ t, ¬ E (repeated d t) := by
  intro t h
  obtain ⟨_, _, hp, hq⟩ := needs _ h
  exact different (hp.symm.trans hq)

/-- A feasible event requiring two distinct responses has a nonempty
ordinary cell and an empty repeated-entry cell. Observation cells are
paired separately for every candidate a. -/
theorem event_contrast [∀ v, DecidableEq (R v)] (d : Values R) (r : ParentRow R D)
    {E : Tables R D → Prop} {v : V} {x y : D v}
    (different : x ≠ y) (needs : Demands E v x y) (feasible : ∃ t, E t) :
    (∀ a t, exchange d r a (exchange d r a t) = t) ∧
    (∀ a t, Solves r t a ↔ Solves r (repeated d (exchange d r a t)) a) ∧
    (∃ t, E t ∧ ∃ p q, p ≠ q ∧ t v p = x ∧ t v q = y) ∧
    (∀ t, ¬ E (repeated d t)) :=
  ⟨exchange_twice d r, solves_iff d r, distinct_rows different needs feasible,
    repeated_impossible d different needs⟩

end Mec.CtfMec.RandomTables
