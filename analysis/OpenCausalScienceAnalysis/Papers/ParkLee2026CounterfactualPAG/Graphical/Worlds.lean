prelude
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.FiniteCounting
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Ranked

/-!
# A response vector for each occurrence (Appendix C.6)

Each world has an equation, a constant or a reference for each coordinate.
The reference names a world supplying this coordinate. All worlds share
one table draw. The graph enters via its parent-row maps and a strict order.
-/

namespace Mec.CtfMec.Worlds

open RandomTables FiniteCounting
open scoped Classical
variable {V W : Type} {D R : V → Type}

inductive Input (W A : Type)
  | free
  | fixed (a : A)
  | copy (world : W)

abbrev Plan (W : Type) (D : V → Type) := W → ∀ v, Input W (D v)
abbrev Requirement (W : Type) (D : V → Type) := W → ∀ v, D v → Prop
abbrev Scene (W : Type) (D : V → Type) := (i : W × V) → D i.2

def update (r : ParentRow R D) (s : Plan W D) (t : Tables R D)
    (a : Scene W D) (i : W × V) : D i.2 :=
  match s i.1 i.2 with
  | .free => t i.2 (r i.2 (fun v => a (i.1, v)))
  | .fixed x => x
  | .copy w => a (w, i.2)

structure Ordered (r : ParentRow R D) (s : Plan W D) (k : W × V → Nat) : Prop where
  parents : ∀ w v, s w v = .free → ∀ a b : Values D,
    (∀ u, k (w,u) < k (w,v) → a u = b u) → r v a = r v b
  child : ∀ w v z, s w v = .copy z → k (z,v) < k (w,v)

def Solved (r : ParentRow R D) (s : Plan W D) (t : Tables R D) (a : Scene W D) : Prop :=
  ∀ i, update r s t a i = a i

theorem earlier {r : ParentRow R D} {s : Plan W D} {k : W × V → Nat}
    (order : Ordered r s k) (t : Tables R D) :
    Ranked.Earlier (A := fun i : W × V => D i.2) k (update r s t) := by
  rintro ⟨w,v⟩ a b h
  cases e : s w v with
  | fixed x => simp only [update, e]
  | copy z =>
    simp only [update, e]
    exact h _ (order.child w v z e)
  | free =>
    simp only [update, e]
    exact congrArg (t v) (order.parents w v e (fun u => a (w,u)) (fun u => b (w,u))
      (fun u hu => h (w,u) hu))

theorem unique_scene (d : Values D) {r : ParentRow R D} {s : Plan W D} {k : W × V → Nat}
    (order : Ordered r s k) (t : Tables R D) :
    ∃ a, Solved r s t a ∧ ∀ b, Solved r s t b → b = a :=
  Ranked.unique_solution (fun i => d i.2) k _ (earlier order t)

def Claims (q : Requirement W D) (a : Scene W D) : Prop :=
  ∀ w v x, q w v x → a (w,v) = x

def Event (r : ParentRow R D) (s : Plan W D) (q : Requirement W D)
    (t : Tables R D) : Prop := ∃ a, Solved r s t a ∧ Claims q a

def Interventions (s : Plan W D) (a : Scene W D) : Prop :=
  (∀ w v x, s w v = .fixed x → a (w,v) = x) ∧
  (∀ w v z, s w v = .copy z → a (w,v) = a (z,v))

def Coherent (r : ParentRow R D) (s : Plan W D) (a : Scene W D) : Prop :=
  ∀ w z v, s w v = .free → s z v = .free →
    r v (fun u => a (w,u)) = r v (fun u => a (z,u)) → a (w,v) = a (z,v)

def Accept (r : ParentRow R D) (s : Plan W D) (q : Requirement W D) (a : Scene W D) : Prop :=
  Claims q a ∧ Interventions s a ∧ Coherent r s a

variable {r : ParentRow R D} {s : Plan W D} {q : Requirement W D}
    {t : Tables R D} {a : Scene W D}

theorem free_value (sol : Solved r s t a) {w : W} {v : V} (free : s w v = .free) :
    t v (r v (fun u => a (w,u))) = a (w,v) := by
  simpa only [update, free] using sol (w,v)

theorem record (sol : Solved r s t a) (claims : Claims q a) : Accept r s q a := by
  refine ⟨claims, ⟨?_, ?_⟩, ?_⟩
  · intro w v x e
    simpa only [update,e] using (sol (w,v)).symm
  · intro w v z e
    simpa only [update,e] using (sol (w,v)).symm
  · intro w z v f g eq
    exact (free_value sol f).symm.trans ((congrArg (t v) eq).trans (free_value sol g))

def Used (r : ParentRow R D) (s : Plan W D) (a : Scene W D) (v : V) (p : R v) (w : W) :
    Prop := s w v = .free ∧ r v (fun u => a (w,u)) = p

noncomputable def fill (d : Values D) (r : ParentRow R D) (s : Plan W D) (a : Scene W D) :
    Tables R D :=
  fun v p => if h : ∃ w, Used r s a v p w then a (Classical.choose h,v) else d v

theorem fill_solves (d : Values D) (ok : Accept r s q a) : Solved r s (fill d r s a) a := by
  rintro ⟨w,v⟩
  cases e : s w v with
  | fixed x =>
    simp only [update,e]
    exact (ok.2.1.1 w v x e).symm
  | copy z =>
    simp only [update,e]
    exact (ok.2.1.2 w v z e).symm
  | free =>
    have h : ∃ z, Used r s a v (r v (fun u => a (w,u))) z := ⟨w,e,rfl⟩
    have u := Classical.choose_spec h
    simp only [update,e,fill,dite_eq_left h]
    exact ok.2.2 _ w v u.1 e u.2

theorem feasible_iff (d : Values D) (r : ParentRow R D) (s : Plan W D) (q : Requirement W D) :
    (∃ t, Event r s q t) ↔ ∃ a, Accept r s q a := by
  constructor
  · rintro ⟨_,a,sol,claims⟩
    exact ⟨a, record sol claims⟩
  · rintro ⟨a,ok⟩
    exact ⟨fill d r s a,a,fill_solves d ok,ok.1⟩

def Normal (s : Plan W D) (q : Requirement W D) : Prop :=
  ∀ w v x, q w v x → s w v = .free

theorem constant_event {k : W × V → Nat} (order : Ordered r s k)
    (normal : Normal s q) (d : Values D) (same : ∀ w v x, q w v x → d v = x) :
    Event r s q (constant d) := by
  obtain ⟨a, ha, _⟩ := unique_scene d order (constant d)
  exact ⟨a,ha,fun w v x h => (free_value ha (normal w v x h)).symm.trans (same w v x h)⟩


/-- The one-value test is pairwise. A common choice does not have to be supplied. -/
theorem common_choice (d : Values D)
    (same : ∀ w z v x y, q w v x → q z v y → x = y) :
    ∃ b : Values D, ∀ w v x, q w v x → b v = x := by
  let b : Values D := fun v =>
    if h : ∃ y, ∃ z, q z v y then Classical.choose h else d v
  refine ⟨b, ?_⟩
  intro w v x hx
  have h : ∃ y, ∃ z, q z v y := ⟨x,w,hx⟩
  obtain ⟨z,hz⟩ := Classical.choose_spec h
  unfold b
  rw [dite_eq_left h]
  exact same z w v _ x hz hx

theorem one_value_positive (d : Values D) (e : Enumeration (Tables R D))
    {k : W × V → Nat} (order : Ordered r s k) (normal : Normal s q)
    (same : ∀ w z v x y, q w v x → q z v y → x = y) :
    0 < prob e (Event r s q) := by
  obtain ⟨b,h⟩ := common_choice d same
  exact prob_positive e ⟨constant b, constant_event order normal b h⟩

theorem impossible_zero (d : Values D) (e : Enumeration (Tables R D))
    (no : ¬ ∃ a, Accept r s q a) : prob e (Event r s q) = 0 :=
  prob_zero e (fun t h => no ((feasible_iff d r s q).mp ⟨t,h⟩))

theorem needs (r : ParentRow R D) (normal : Normal s q)
    {v : V} {x y : D v} {w z : W} (hx : q w v x) (hy : q z v y) :
    Demands (Event r s q) v x y := by
  rintro t ⟨a,sol,claims⟩
  exact ⟨_,_,(free_value sol (normal w v x hx)).trans (claims w v x hx),
    (free_value sol (normal z v y hy)).trans (claims z v y hy)⟩

theorem probability_contrast [∀ v, DecidableEq (R v)] (e : Enumeration (Tables R D))
    (out : Enumeration (Values D)) (base : Values R) (d : Values D)
    (normal : Normal s q) {v : V} {x y : D v} {w z : W}
    (hx : q w v x) (hy : q z v y) (ne : x ≠ y) (ok : Accept r s q a) :
    (∀ b, prob e (fun t => Solves r t b) = 1 / (out.draws.length : Rat) ∧
          prob e (fun t => Solves r (repeated base t) b) = 1 / (out.draws.length : Rat) ∧
          0 < prob e (fun t => Solves r t b)) ∧
    0 < prob e (Event r s q) ∧ prob e (fun t => Event r s q (repeated base t)) = 0 :=
  claim_one e out base r ne (needs r normal hx hy) ((feasible_iff d r s q).mpr ⟨a,ok⟩)

end Mec.CtfMec.Worlds
