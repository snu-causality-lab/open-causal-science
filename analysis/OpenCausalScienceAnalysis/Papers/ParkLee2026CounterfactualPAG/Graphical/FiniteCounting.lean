prelude
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.RandomTables
import Init.Data.List.Perm
import Init.Data.List.Count
import Init.Data.Rat.Lemmas
import Init.Classical

/-!
# Exact probabilities for finite table draws and selector worlds

The sample space is specified by any exhaustive, duplicate-free, nonempty
list of draws. All probabilities below are rational fractions of its length.
-/

namespace Mec.CtfMec.FiniteCounting

variable {A B : Type}

structure Enumeration (A : Type) where
  draws : List A
  distinct : draws.Nodup
  covers : ∀ x, x ∈ draws
  nonempty : 0 < draws.length

open scoped Classical

noncomputable def test (E : A → Prop) (x : A) : Bool := decide (E x)

theorem test_iff (E : A → Prop) (x : A) : test E x = true ↔ E x :=
  ⟨of_decide_eq_true, decide_eq_true⟩

noncomputable def hits (e : Enumeration A) (E : A → Prop) : Nat :=
  e.draws.countP (test E)

noncomputable def prob (e : Enumeration A) (E : A → Prop) : Rat :=
  (hits e E : Rat) / e.draws.length

theorem hits_congr (e : Enumeration A) {E F : A → Prop}
    (h : ∀ x, E x ↔ F x) : hits e E = hits e F :=
  List.countP_congr (fun x _ => (test_iff E x).trans ((h x).trans (test_iff F x).symm))

theorem prob_congr (e : Enumeration A) {E F : A → Prop}
    (h : ∀ x, E x ↔ F x) : prob e E = prob e F := by
  unfold prob
  rw [hits_congr e h]

theorem hits_positive (e : Enumeration A) {E : A → Prop} (h : ∃ x, E x) :
    0 < hits e E := by
  obtain ⟨x, hx⟩ := h
  exact List.countP_pos_iff.mpr ⟨x, e.covers x, (test_iff E x).mpr hx⟩

theorem prob_positive (e : Enumeration A) {E : A → Prop} (h : ∃ x, E x) :
    0 < prob e E := by
  unfold prob
  rw [Rat.div_def]
  exact Rat.mul_pos (Rat.natCast_pos.mpr (hits_positive e h))
    (Rat.inv_pos.mpr (Rat.natCast_pos.mpr e.nonempty))

theorem prob_zero (e : Enumeration A) {E : A → Prop} (h : ∀ x, ¬ E x) :
    prob e E = 0 := by
  have none : hits e E = 0 :=
    List.countP_eq_zero.mpr (fun x _ hx => h x ((test_iff E x).mp hx))
  unfold prob
  rw [none, Rat.div_def]
  exact Rat.zero_mul _

/-- Reindex all draws, never just the successful ones. -/
theorem hits_bijection (e : Enumeration A) (f : A → A)
    (inj : ∀ x y, f x = f y → x = y) (onto : ∀ y, ∃ x, f x = y)
    {E F : A → Prop} (h : ∀ x, E x ↔ F (f x)) :
    hits e E = hits e F := by
  have nd : (e.draws.map f).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp
      (fun {x y} hne eq => hne (inj x y eq)) e.distinct)
  have perm : (e.draws.map f).Perm e.draws := by
    apply (List.perm_ext_iff_of_nodup nd e.distinct).mpr
    intro y
    obtain ⟨x, hx⟩ := onto y
    exact ⟨fun _ => e.covers y, fun _ => List.mem_map.mpr ⟨x, e.covers x, hx⟩⟩
  unfold hits
  rw [← perm.countP_eq (test F), List.countP_map]
  exact List.countP_congr fun x _ =>
    (test_iff E x).trans ((h x).trans (test_iff F (f x)).symm)

theorem hits_involution (e : Enumeration A) (f : A → A) (inv : ∀ x, f (f x) = x)
    {E F : A → Prop} (h : ∀ x, E x ↔ F (f x)) : hits e E = hits e F :=
  hits_bijection e f (fun x y eq => (inv x).symm.trans ((congrArg f eq).trans (inv y)))
    (fun y => ⟨f y, inv y⟩) h

theorem hits_singleton (e : Enumeration A) (a : A) :
    hits e (fun x => x = a) = 1 := by
  let p := test (fun x => x = a)
  have nd : (e.draws.filter p).Nodup := List.Pairwise.filter p e.distinct
  have one : [a].Nodup := List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
  have perm : (e.draws.filter p).Perm [a] := by
    apply (List.perm_ext_iff_of_nodup nd one).mpr
    intro x
    rw [List.mem_filter, List.mem_singleton]
    exact ⟨fun h => (test_iff _ _).mp h.2, fun hx => ⟨e.covers x, (test_iff _ _).mpr hx⟩⟩
  exact List.countP_eq_length_filter.trans perm.length_eq

/-! Sum the counts over the output vector, one input draw at a time. -/

def total (xs : List B) (f : B → Nat) : Nat :=
  match xs with
  | [] => 0
  | b :: bs => f b + total bs f

theorem total_add (xs : List B) (f g : B → Nat) :
    total xs (fun b => f b + g b) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    change f b + g b + total bs (fun c => f c + g c) =
      f b + total bs f + (g b + total bs g)
    rw [ih, Nat.add_assoc, Nat.add_assoc, Nat.add_left_comm (g b)]

theorem total_const (xs : List B) (f : B → Nat) (n : Nat) (h : ∀ b, f b = n) :
    total xs f = xs.length * n := by
  induction xs with
  | nil => exact (Nat.zero_mul n).symm
  | cons b bs ih =>
    rw [total, h, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem total_indicator (e : Enumeration B) (a : B) :
    total e.draws (fun b => if test (fun t => t = b) a then 1 else 0) = 1 := by
  have aux (xs : List B) :
      total xs (fun b => if test (fun t => t = b) a then 1 else 0) =
      xs.countP (test (fun b => a = b)) := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [total, ih, List.countP_cons, Nat.add_comm]
      rfl
  rw [aux]
  exact (hits_congr e (fun b => (Eq.comm : a = b ↔ b = a))).trans (hits_singleton e a)

/-- The fibers of a function partition an arbitrary finite list of inputs. -/
theorem total_counts (e : Enumeration B) (xs : List A) (f : A → B) :
    total e.draws (fun b => xs.countP (test (fun x => f x = b))) = xs.length := by
  induction xs with
  | nil =>
    exact (total_const e.draws _ 0 (fun _ => List.countP_nil)).trans (Nat.mul_zero _)
  | cons x xs ih =>
    have split :
        (fun b => (x :: xs).countP (test (fun t => f t = b))) =
        (fun b => xs.countP (test (fun t => f t = b)) +
          if test (fun t => t = b) (f x) then 1 else 0) := by
      apply funext
      intro b
      rw [List.countP_cons]
      rfl
    rw [split, total_add, ih, total_indicator, List.length_cons]

theorem ratio_of_product {n k : Nat} (hn : 0 < n) (hk : 0 < k) :
    (k : Rat) / ((n * k : Nat) : Rat) = 1 / (n : Rat) := by
  have pn := Rat.natCast_pos.mpr hn
  have pk := Rat.natCast_pos.mpr hk
  have eq : (1 : Rat) / n * ((n : Rat) * k) = k := by
    rw [← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt pn), Rat.one_mul]
  rw [Rat.natCast_mul]
  exact (congrArg (fun a : Rat => a / ((n : Rat) * k)) eq.symm).trans
    (Rat.mul_div_cancel (Rat.ne_of_gt (Rat.mul_pos pn pk)))

/-- Equal fiber counts force the exact normalized probability. -/
theorem uniform_output (e : Enumeration A) (out : Enumeration B) (f : A → B)
    (equal : ∀ b c, hits e (fun x => f x = b) = hits e (fun x => f x = c)) (a : B) :
    prob e (fun x => f x = a) = 1 / (out.draws.length : Rat) := by
  let k := hits e (fun x => f x = a)
  have size : e.draws.length = out.draws.length * k :=
    (total_counts out e.draws f).symm.trans
      (total_const out.draws _ k (fun b => equal b a))
  have hk : 0 < k := by
    cases h : k with
    | zero =>
      have pos := e.nonempty
      rw [size, h, Nat.mul_zero] at pos
      exact pos
    | succ n => exact Nat.succ_pos n
  unfold prob
  rw [size]
  exact ratio_of_product out.nonempty hk

/-! ## Claim 1 -/

open RandomTables

section TableModel

variable {V : Type} {R D : V → Type}

/-- The default outputs in the repeated-entry model. -/
def defaults (d : Values R) (t : Tables R D) : Values D := fun v => t v (d v)

theorem solves_defaults (d : Values R) (r : ParentRow R D) (a : Values D) (t : Tables R D) :
    Solves r (repeated d t) a ↔ defaults d t = a :=
  ⟨fun h => funext h, fun h v => congrFun h v⟩

/-- Relabel the outputs to pair draws for two different default assignments. -/
noncomputable def relabel (a b : Values D) (t : Tables R D) : Tables R D :=
  fun v p => swapRow (a v) (b v) (t v p)

theorem relabel_twice (a b : Values D) (t : Tables R D) :
    relabel a b (relabel a b t) = t := by
  apply funext
  intro v
  apply funext
  intro p
  exact swap_twice (a v) (b v) (t v p)

theorem swap_iff {C : Type} [DecidableEq C] (a b z : C) :
    z = a ↔ swapRow a b z = b := by
  constructor
  · intro h
    rw [h, swap_default]
  · intro h
    exact (swap_twice a b z).symm.trans
      ((congrArg (swapRow a b) h).trans (swap_selected a b))

theorem repeated_counts (e : Enumeration (Tables R D)) (d : Values R) (a b : Values D) :
    hits e (fun t => defaults d t = a) = hits e (fun t => defaults d t = b) := by
  apply hits_involution e (relabel a b) (relabel_twice a b)
  intro t
  exact ⟨fun h => funext fun v => (swap_iff (a v) (b v) (t v (d v))).mp (congrFun h v),
         fun h => funext fun v => (swap_iff (a v) (b v) (t v (d v))).mpr (congrFun h v)⟩

/-- The cell permutation in RandomTables acts on the complete table draws.
In particular, repeated tables are weighted by their preimage counts. -/
theorem table_counts (e : Enumeration (Tables R D)) (d : Values R) (r : ParentRow R D)
    (a : Values D) :
    hits e (fun t => Solves r t a) = hits e (fun t => Solves r (repeated d t) a) := by
  obtain ⟨inj, onto, mem⟩ := cell_bijection d r a
  exact hits_bijection e (exchange d r a) inj onto mem

theorem table_observations (e : Enumeration (Tables R D)) (out : Enumeration (Values D))
    (d : Values R) (r : ParentRow R D) (a : Values D) :
    prob e (fun t => Solves r t a) = 1 / (out.draws.length : Rat) ∧
    prob e (fun t => Solves r (repeated d t) a) = 1 / (out.draws.length : Rat) ∧
    0 < prob e (fun t => Solves r t a) := by
  have rep : prob e (fun t => Solves r (repeated d t) a) = 1 / (out.draws.length : Rat) :=
    (prob_congr e (solves_defaults d r a)).trans
      (uniform_output e out (defaults d) (repeated_counts e d) a)
  have same : prob e (fun t => Solves r t a) =
      prob e (fun t => Solves r (repeated d t) a) := by
    unfold prob
    rw [table_counts e d r a]
  obtain ⟨t, h, _⟩ := observation_possible d r a
  exact ⟨same.trans rep, rep, prob_positive e ⟨t, h⟩⟩

/-- Even when the rows are functions of the entire draw, a common
requested output per variable gives a strictly positive joint probability. -/
theorem common_positive (e : Enumeration (Tables R D)) {K : Type} (a : Values D)
    (target : K → V) (readRow : ∀ k, Tables R D → R (target k)) :
    0 < prob e (fun t => ∀ k, t (target k) (readRow k t) = a (target k)) :=
  prob_positive e (common_values a target readRow)

/-- For the *whole* event E, the deterministic witness makes its probability
positive, and the conflicting requirements preclude it under repeated entries. -/
theorem claim_one (e : Enumeration (Tables R D)) (out : Enumeration (Values D))
    (d : Values R) (r : ParentRow R D) {E : Tables R D → Prop}
    {v : V} {x y : D v} (different : x ≠ y) (needs : Demands E v x y)
    (feasible : ∃ t, E t) :
    (∀ a, prob e (fun t => Solves r t a) = 1 / (out.draws.length : Rat) ∧
          prob e (fun t => Solves r (repeated d t) a) = 1 / (out.draws.length : Rat) ∧
          0 < prob e (fun t => Solves r t a)) ∧
    0 < prob e E ∧ prob e (fun t => E (repeated d t)) = 0 := by
  obtain ⟨_, _, ⟨t, ht, _⟩, impossible⟩ := event_contrast d r different needs feasible
  exact ⟨table_observations e out d r, prob_positive e ⟨t, ht⟩, prob_zero e impossible⟩

end TableModel

end Mec.CtfMec.FiniteCounting
