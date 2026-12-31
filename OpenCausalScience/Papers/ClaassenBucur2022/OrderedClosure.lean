module
public import OpenCausalScience.Papers.ClaassenBucur2022.OrderedTriples

/-! # Closure of the ordered-triple recurrence

Definition 2 starts with unshielded triples and adds triples whose
collider and noncollider prerequisites have already appeared. The limit
of the rounds is the least closed set. An insertion worklist that adds
only enabled triples and terminates with no enabled triple missing has
the same membership.
-/

namespace OpenCausalScience.Papers.ClaassenBucur2022.OrderedClosure

open OrderedTriples

@[expose] public section

variable {n : Nat}

abbrev TripleSet (n : Nat) := Fin n → Fin n → Fin n → Prop

def InOrder (g : MarkedGraph n) (a b c : Fin n) : Prop :=
  ∃ round, orderedWithin g round a b c = true

def Extension (g : MarkedGraph n) (seen : TripleSet n) (a b c : Fin n) : Prop :=
  ∃ q, seen q a b ∧ g.collider q a b = true ∧
    seen q a c ∧ g.collider q a c = false

def Enabled (g : MarkedGraph n) (seen : TripleSet n) (a b c : Fin n) : Prop :=
  isTriple g a b c = true ∧ (Extension g seen a b c ∨ Extension g seen c b a)

structure Closed (g : MarkedGraph n) (seen : TripleSet n) : Prop where
  base : ∀ {a b c}, orderedWithin g 0 a b c = true → seen a b c
  step : ∀ {a b c}, Enabled g seen a b c → seen a b c

private theorem extension_of_round {g : MarkedGraph n} {seen : TripleSet n}
    {round : Nat} {a b c : Fin n}
    (inside : ∀ u v w, orderedWithin g round u v w = true → seen u v w)
    (premises : Extension g (fun u v w => orderedWithin g round u v w = true) a b c) :
    Extension g seen a b c := by
  obtain ⟨q, first, collider, second, noncollider⟩ := premises
  exact ⟨q, inside _ _ _ first, collider, inside _ _ _ second, noncollider⟩

theorem ordered_round_subset_of_closed {g : MarkedGraph n} {seen : TripleSet n}
    (closed : Closed g seen) (round : Nat) :
    ∀ a b c, orderedWithin g round a b c = true → seen a b c := by
  induction round with
  | zero => exact fun _ _ _ => closed.base
  | succ round ih =>
    intro a b c found
    rcases (ordered_succ_iff g round a b c).mp found with early | ⟨triple, agrees⟩
    · exact ih _ _ _ early
    · exact closed.step ⟨triple, agrees.imp (extension_of_round ih) (extension_of_round ih)⟩

private theorem extension_in_round {g : MarkedGraph n} {a b c : Fin n}
    (found : Extension g (InOrder g) a b c) :
    ∃ k, Extension g (fun u v w => orderedWithin g k u v w = true) a b c := by
  obtain ⟨q, ⟨r₁, first⟩, collider, ⟨r₂, second⟩, noncollider⟩ := found
  exact ⟨max r₁ r₂, q, ordered_mono g _ _ _ first (Nat.le_max_left ..), collider,
    ordered_mono g _ _ _ second (Nat.le_max_right ..), noncollider⟩

theorem ordered_closure (g : MarkedGraph n) : Closed g (InOrder g) where
  base found := ⟨0, found⟩
  step := by
    intro a b c found
    obtain ⟨triangle, first | second⟩ := found
    · obtain ⟨k, route⟩ := extension_in_round first
      exact ⟨k + 1, (ordered_succ_iff g k a b c).2 (.inr ⟨triangle, .inl route⟩)⟩
    · obtain ⟨k, route⟩ := extension_in_round second
      exact ⟨k + 1, (ordered_succ_iff g k a b c).2 (.inr ⟨triangle, .inr route⟩)⟩

theorem ordered_closure_least {g : MarkedGraph n} {seen : TripleSet n}
    (closed : Closed g seen) {a b c : Fin n} (found : InOrder g a b c) :
    seen a b c := by
  obtain ⟨round, found⟩ := found
  exact ordered_round_subset_of_closed closed round a b c found

/-- A run can either retain the initial unshielded triples or insert one
currently enabled triple. This models the membership of a worklist and
does not constrain queue ordering or give a running-time bound. -/
inductive Insertions (g : MarkedGraph n) : TripleSet n → Prop
  | start : Insertions g (fun a b c => orderedWithin g 0 a b c = true)
  | insert {seen : TripleSet n} {a b c : Fin n} :
      Insertions g seen → Enabled g seen a b c →
      Insertions g (fun u v w => seen u v w ∨ (u = a ∧ v = b ∧ w = c))

private theorem insertions_subset {g : MarkedGraph n} {seen : TripleSet n}
    (run : Insertions g seen) :
    ∀ a b c, seen a b c → InOrder g a b c := by
  induction run with
  | start => exact fun _ _ _ h => (ordered_closure g).base h
  | insert _ enabled ih =>
    intro a b c found
    rcases found with past | ⟨rfl, rfl, rfl⟩
    · exact ih _ _ _ past
    · apply (ordered_closure g).step
      obtain ⟨triple, first | second⟩ := enabled
      · obtain ⟨q, left, collider, right, noncollider⟩ := first
        exact ⟨triple, .inl ⟨q, ih _ _ _ left, collider, ih _ _ _ right, noncollider⟩⟩
      · obtain ⟨q, left, collider, right, noncollider⟩ := second
        exact ⟨triple, .inr ⟨q, ih _ _ _ left, collider, ih _ _ _ right, noncollider⟩⟩

theorem completed_insertions_iff_rounds {g : MarkedGraph n} {seen : TripleSet n}
    (run : Insertions g seen) (closed : Closed g seen) (a b c : Fin n) :
    seen a b c ↔ InOrder g a b c :=
  ⟨insertions_subset run a b c, ordered_closure_least closed⟩

end

end OpenCausalScience.Papers.ClaassenBucur2022.OrderedClosure
