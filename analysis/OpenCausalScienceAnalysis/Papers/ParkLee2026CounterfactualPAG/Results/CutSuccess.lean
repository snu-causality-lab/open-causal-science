import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.FactorId
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Ranked

/-!
# CUT-REDUCE on success

Response indices, observed variables and buckets have separate types.
Parent sets H are those in a chosen completion, not the argument lists of
the structural functions. Only inclusion of the latter in H is required.
-/

noncomputable section

namespace Mec.CtfMec.CutSuccess

open Mec
open scoped Classical

variable {n : ℕ} {I B : Type} {X : Fin n → Type}

structure Query (I B : Type) (X : Fin n → Type) where
  owner : I → Fin n
  bucket : Fin n → B
  queried : I → Prop
  want : ∀ v, X v
  pick : B → Option I

abbrev Ref (q : Query I B X) (v : Fin n) := {j : I // q.owner j = v}
abbrev Slot (q : Query I B X) (v : Fin n) := X v ⊕ Ref q v
abbrev Plan (q : Query I B X) := I → ∀ v, Slot q v
abbrev Parents (n : ℕ) := Fin n → Finset (Fin n)
abbrev Values (X : Fin n → Type) := ∀ v, X v
abbrev Responses (q : Query I B X) := ∀ i, X (q.owner i)

variable {q : Query I B X} {s : Plan q} {H : Parents n}

/-- A supplied value has no specified literal, regardless of supplier identity. -/
def kind {v : Fin n} : Slot q v → Option (X v)
  | .inl x => some x
  | .inr _ => none

def Chosen (q : Query I B X) (v : Fin n) : Prop := ∃ r, q.pick (q.bucket v) = some r

def Given (q : Query I B X) (v : Fin n) : Prop := ∃ i, q.queried i ∧ q.owner i = v

inductive Live (q : Query I B X) (s : Plan q) (H : Parents n) : I → Prop
  | root {i} : q.queried i → Live q s H i
  | supply {i v} (j : Ref q v) : Live q s H i → v ∈ H (q.owner i) →
      s i v = .inr j → Live q s H j.val

/-- Line 1, the common outside parents of a bucket, and the two tests
restricted to the consequences needed in a single completion. -/
structure Success (q : Query I B X) (s : Plan q) (H : Parents n) : Prop where
  start : ∀ i, q.queried i → Chosen q (q.owner i)
  owner_pick : ∀ b r, q.pick b = some r → q.bucket (q.owner r) = b
  live_pick : ∀ b r, q.pick b = some r → Live q s H r
  visit : ∀ b r, q.pick b = some r → ∀ v, v ∈ H (q.owner r) →
    q.bucket v ≠ b → kind (s r v) = none → Chosen q v
  common : ∀ w r v, q.bucket w = q.bucket r → v ∈ H w →
    q.bucket v ≠ q.bucket w → v ∈ H r
  inside : ∀ i, Live q s H i → ∀ v, v ∈ H (q.owner i) →
    q.bucket v = q.bucket (q.owner i) → kind (s i v) = none
  outside : ∀ i r, Live q s H i → Live q s H r →
    q.bucket (q.owner i) = q.bucket (q.owner r) → ∀ v, v ∈ H (q.owner i) →
    q.bucket v ≠ q.bucket (q.owner i) → kind (s i v) = kind (s r v)

/-- The consistency preprocessing may turn a matching constant into
a reference to a queried response of the same variable. -/
def Rewire (q : Query I B X) (raw s : Plan q) : Prop :=
  ∀ i v, raw i v = s i v ∨ ∃ j : Ref q v, q.queried j.val ∧
    raw i v = .inl (q.want v) ∧ s i v = .inr j

/-- Only references to the same underlying variable are well typed. -/
def fetch (a : Responses q) {v : Fin n} (j : Ref q v) : X v :=
  j.property ▸ a j.val

def readSlot (a : Responses q) {v : Fin n} : Slot q v → X v
  | .inl x => x
  | .inr j => fetch a j

def Wants (q : Query I B X) (a : Responses q) : Prop :=
  ∀ i, q.queried i → a i = q.want (q.owner i)

theorem fetch_eq {a : Responses q} {t : Values X} {v : Fin n}
    (j : Ref q v) (e : a j.val = t (q.owner j.val)) : fetch a j = t v := by
  rcases j with ⟨j, hj⟩
  change q.owner j = v at hj
  subst v
  exact e

theorem Rewire.read_eq {raw : Plan q} (swap : Rewire q raw s)
    {a : Responses q} (h : Wants q a) (i : I) (v : Fin n) :
    readSlot a (raw i v) = readSlot a (s i v) := by
  rcases swap i v with eq | ⟨j, hj, hr, hs⟩
  · rw [eq]
  · rw [hr, hs]
    exact (fetch_eq (t := q.want) j (h _ hj)).symm

/-- Inputs of an internal edge use the constructed parent response.
Elsewhere a supplied value is represented by the same parent's response
even if the original suppliers were distinct. -/
def prescribed (s : Plan q) (w v : Fin n) : Option (X v) :=
  if q.bucket v = q.bucket w then none
  else (q.pick (q.bucket w)).bind fun r => kind (s r v)

def row (s : Plan q) (t : Values X) (w v : Fin n) : X v :=
  (prescribed s w v).getD (t v)

theorem Success.kind_eq (ok : Success q s H) {i : I} (hi : Live q s H i)
    (chosen : Chosen q (q.owner i)) {v : Fin n} (hv : v ∈ H (q.owner i)) :
    kind (s i v) = prescribed s (q.owner i) v := by
  unfold prescribed
  by_cases e : q.bucket v = q.bucket (q.owner i)
  · rw [ite_eq_left e]
    exact ok.inside i hi v hv e
  · obtain ⟨r, hr⟩ := chosen
    rw [ite_eq_right e, hr]
    exact ok.outside i r hi (ok.live_pick _ _ hr) (ok.owner_pick _ _ hr).symm v hv e

theorem Success.parent_chosen (ok : Success q s H) {w v : Fin n}
    (chosen : Chosen q w) (hv : v ∈ H w) (supplied : prescribed s w v = none) :
    Chosen q v := by
  obtain ⟨r, hr⟩ := chosen
  by_cases e : q.bucket v = q.bucket w
  · refine ⟨r, ?_⟩
    rw [e]
    exact hr
  · have same := (ok.owner_pick _ _ hr).symm
    have hp := ok.common w (q.owner r) v same hv e
    unfold prescribed at supplied
    rw [ite_eq_right e, hr] at supplied
    exact ok.visit _ r hr v hp e supplied

theorem Success.live_chosen (ok : Success q s H) {i : I} (hi : Live q s H i) :
    Chosen q (q.owner i) := by
  induction hi with
  | root h => exact ok.start _ h
  | supply j h hv hs ih =>
    rw [j.property]
    apply ok.parent_chosen ih hv
    rw [← ok.kind_eq h ih hv, hs]
    rfl

theorem Success.given_chosen (ok : Success q s H) {v : Fin n} (h : Given q v) :
    Chosen q v := by
  obtain ⟨i, hi, rfl⟩ := h
  exact ok.start _ hi

variable {L : Type} {U : L → Type}
variable {M : Mech n X L U} {u : ∀ l, U l}

def step (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l)
    (a : Responses q) (i : I) : X (q.owner i) :=
  M.f (q.owner i) (fun v => readSlot a (s i v)) u

def Solves (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) (a : Responses q) : Prop :=
  ∀ i, step s M u a i = a i

def Event (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) : Prop :=
  ∃ a, Solves s M u a ∧ Wants q a

theorem Rewire.event_iff {raw : Plan q} (swap : Rewire q raw s)
    (M : Mech n X L U) (u : ∀ l, U l) : Event raw M u ↔ Event s M u := by
  have eq (a : Responses q) (ha : Wants q a) (i : I) :
      step raw M u a i = step s M u a i :=
    M.f_pa (q.owner i) _ _ u (fun v _ => swap.read_eq ha i v)
  constructor
  · rintro ⟨a, sol, h⟩
    exact ⟨a, fun i => (eq a h i).symm.trans (sol i), h⟩
  · rintro ⟨a, sol, h⟩
    exact ⟨a, fun i => (eq a h i).trans (sol i), h⟩

theorem step_earlier (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) :
    Ranked.Earlier (A := fun i => X (q.owner i)) (fun i => M.rank (q.owner i)) (step s M u) := by
  intro i a b same
  unfold step
  apply M.f_pa
  intro v hv
  cases s i v with
  | inl _ => rfl
  | inr j =>
    have lt : M.rank (q.owner j.val) < M.rank (q.owner i) := by
      rw [j.property]
      exact M.pa_rank hv
    change fetch a j = fetch b j
    unfold fetch
    rw [same j.val lt]

variable [∀ v, Inhabited (X v)]

theorem response_solution (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) :
    ∃ a, Solves s M u a ∧ ∀ b, Solves s M u b → b = a :=
  Ranked.unique_solution (A := fun i => X (q.owner i)) (fun _ => default)
    (fun i => M.rank (q.owner i)) _ (step_earlier s M u)

/-- The unselected coordinates are padded with defaults and will never
be summed over. They cannot supply actual inputs of selected variables. -/
def reducedStep (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l)
    (t : Values X) (w : Fin n) : X w :=
  if Chosen q w then M.f w (row s t w) u else default

def Fixed (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) (t : Values X) : Prop :=
  ∀ w, reducedStep s M u t w = t w

theorem reduced_earlier (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) :
    Ranked.Earlier (A := X) M.rank (reducedStep s M u) := by
  intro w a b same
  unfold reducedStep
  by_cases hw : Chosen q w
  · rw [ite_eq_left hw, ite_eq_left hw]
    apply M.f_pa
    intro v hv
    unfold row
    rw [same v (M.pa_rank hv)]
  · rw [ite_eq_right hw, ite_eq_right hw]

theorem reduced_solution (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) :
    ∃ t, Fixed s M u t ∧ ∀ z, Fixed s M u z → z = t :=
  Ranked.unique_solution (A := X) (fun _ => default) M.rank _ (reduced_earlier s M u)

/-- Compare the supplier-indexed equations with the bucket equations at
all reached responses, by induction on the actual mechanism's rank. -/
theorem Success.agree (ok : Success q s H) (sub : ∀ v, M.pa v ⊆ H v)
    {a : Responses q} {t : Values X} (ha : Solves s M u a) (ht : Fixed s M u t) :
    ∀ i, Live q s H i → a i = t (q.owner i) := by
  suffices key : ∀ r : ℕ, ∀ i, M.rank (q.owner i) = r → Live q s H i →
      a i = t (q.owner i) from fun i hi => key _ i rfl hi
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i hr hi
    have selected := ok.live_chosen hi
    have out := ht (q.owner i)
    unfold reducedStep at out
    rw [ite_eq_left selected] at out
    refine (ha i).symm.trans (Eq.trans ?_ out)
    unfold step
    apply M.f_pa
    intro v hv
    have hv' := sub _ hv
    unfold row
    rw [← ok.kind_eq hi selected hv']
    cases e : s i v with
    | inl _ => rfl
    | inr j =>
      have lower : M.rank (q.owner j.val) < r := by
        rw [j.property, ← hr]
        exact M.pa_rank hv
      exact fetch_eq (t := t) j (ih _ lower _ rfl (.supply j hi hv' e))

def RetainedWants (q : Query I B X) (t : Values X) : Prop :=
  ∀ v, Given q v → t v = q.want v

theorem Success.event_iff (ok : Success q s H) (sub : ∀ v, M.pa v ⊆ H v)
    {raw : Plan q} (swap : Rewire q raw s) {t : Values X} (ht : Fixed s M u t) :
    Event raw M u ↔ RetainedWants q t := by
  rw [swap.event_iff M u]
  constructor
  · rintro ⟨a, ha, hq⟩ v ⟨i, hi, rfl⟩
    exact (ok.agree sub ha ht i (.root hi)).symm.trans (hq i hi)
  · intro hw
    obtain ⟨a, ha, _⟩ := response_solution s M u
    exact ⟨a, ha, fun i hi =>
      (ok.agree sub ha ht i (.root hi)).trans (hw _ ⟨i, hi, rfl⟩)⟩

/-- The sum ranges over exactly the retained, unqueried vertices. -/
abbrev Free (q : Query I B X) := {v : Fin n // Chosen q v ∧ ¬ Given q v}
abbrev Index (q : Query I B X) := (v : Free q) → X v.val

def assemble (q : Query I B X) (b : Index q) (v : Fin n) : X v :=
  if hv : Chosen q v then
    if hg : Given q v then q.want v else b ⟨v, hv, hg⟩
  else default

def project (q : Query I B X) (t : Values X) : Index q := fun v => t v.val

theorem project_assemble (q : Query I B X) (b : Index q) : project q (assemble q b) = b := by
  funext v
  unfold project assemble
  rw [dite_eq_left v.property.1, dite_eq_right v.property.2]

theorem Success.assemble_iff (ok : Success q s H) {t : Values X} (ht : Fixed s M u t)
    (b : Index q) :
    assemble q b = t ↔ RetainedWants q t ∧ b = project q t := by
  constructor
  · intro he
    refine ⟨?_, (project_assemble q b).symm.trans (congrArg (project q) he)⟩
    intro v hg
    rw [← he]
    unfold assemble
    rw [dite_eq_left (ok.given_chosen hg), dite_eq_left hg]
  · rintro ⟨hw, rfl⟩
    funext v
    unfold assemble
    by_cases hv : Chosen q v
    · rw [dite_eq_left hv]
      by_cases hg : Given q v
      · rw [dite_eq_left hg, hw v hg]
      · rw [dite_eq_right hg]
        rfl
    · rw [dite_eq_right hv]
      have hx := ht v
      unfold reducedStep at hx
      rw [ite_eq_right hv] at hx
      exact hx

def retained (q : Query I B X) : Finset (Fin n) :=
  Finset.univ.filter (Chosen q)

omit [∀ v, Inhabited (X v)] in
theorem mem_retained (q : Query I B X) (v : Fin n) : v ∈ retained q ↔ Chosen q v := by
  simp only [retained, Finset.mem_filter, Finset.mem_univ, true_and]

def Cell (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) (b : Index q) : Prop :=
  ∀ w ∈ retained q, M.f w (row s (assemble q b) w) u = assemble q b w

theorem cell_iff_fixed (s : Plan q) (M : Mech n X L U) (u : ∀ l, U l) (b : Index q) :
    Cell s M u b ↔ Fixed s M u (assemble q b) := by
  constructor
  · intro c w
    unfold reducedStep
    by_cases hw : Chosen q w
    · rw [ite_eq_left hw]
      exact c w ((mem_retained q w).mpr hw)
    · rw [ite_eq_right hw]
      unfold assemble
      rw [dite_eq_right hw]
  · intro f w hw
    have eq := f w
    unfold reducedStep at eq
    rw [ite_eq_left ((mem_retained q w).mp hw)] at eq
    exact eq

/-- One index tuple works exactly when the initial conjunction holds.
The index is extracted from the unique solution of the constructed system. -/
theorem Success.cell_iff (ok : Success q s H) (sub : ∀ v, M.pa v ⊆ H v)
    {raw : Plan q} (swap : Rewire q raw s) (u : ∀ l, U l) :
    ∃ b₀ : Index q, ∀ b, Cell s M u b ↔ Event raw M u ∧ b = b₀ := by
  obtain ⟨t, ht, unique⟩ := reduced_solution s M u
  refine ⟨project q t, fun b => ?_⟩
  have fixed : Fixed s M u (assemble q b) ↔ assemble q b = t :=
    ⟨unique _, fun e => e.symm ▸ ht⟩
  rw [cell_iff_fixed, fixed, ok.assemble_iff ht, ok.event_iff sub swap ht]

/-! ## The finite sum of counterfactual factors -/

variable [∀ v, Fintype (X v)]

theorem Success.pointwise (ok : Success q s H) (sub : ∀ v, M.pa v ⊆ H v)
    {raw : Plan q} (swap : Rewire q raw s) (u : ∀ l, U l) (mass : ℝ) :
    (if Event raw M u then mass else 0) =
      ∑ b : Index q, if Cell s M u b then mass else 0 := by
  obtain ⟨b₀, e⟩ := ok.cell_iff sub swap u
  by_cases yes : Event raw M u
  · rw [ite_eq_left yes, Finset.sum_eq_single b₀]
    · rw [ite_eq_left ((e b₀).mpr ⟨yes, rfl⟩)]
    · intro b _ ne
      exact ite_eq_right (fun h => ne ((e b).mp h).2)
    · intro h
      exact (h (Finset.mem_univ b₀)).elim
  · rw [ite_eq_right yes]
    symm
    exact Finset.sum_eq_zero fun b _ => ite_eq_right (fun h => yes ((e b).mp h).1)

variable [DecidableEq L] [∀ v, DecidableEq (X v)] [Fintype L] [∀ l, Fintype (U l)]

/-- The event probability in the original response equations equals the
sum of the existing library's ctf-factors. No positivity assumption is
needed for this identity. -/
theorem Success.probability (ok : Success q s H) {raw : Plan q} (swap : Rewire q raw s)
    {P : PMG n} {M0 : ADMG n} (hP : IsPAG P M0)
    (S : SCM n X L U) (hc : S.toMech.CompatPAG M0) (sub : ∀ v, S.toMech.pa v ⊆ H v) :
    @SCM.P n X L U _ _ _ S (Event raw S.toMech) (Classical.decPred _) =
      ∑ b : Index q, FactorId.ctfQ S P (row s (assemble q b)) (assemble q b) (retained q) := by
  have eq (b : Index q) := FactorId.ctfQ_eq_fixP hP S hc
    (row s (assemble q b)) (assemble q b) (retained q)
  simp only [eq]
  unfold FactorId.fixP SCM.P
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  exact ok.pointwise sub swap u (S.prob u)

end Mec.CtfMec.CutSuccess
#print axioms Mec.CtfMec.CutSuccess.fetch_eq
#print axioms Mec.CtfMec.CutSuccess.Rewire.read_eq
#print axioms Mec.CtfMec.CutSuccess.Success.kind_eq
#print axioms Mec.CtfMec.CutSuccess.Success.parent_chosen
#print axioms Mec.CtfMec.CutSuccess.Success.live_chosen
#print axioms Mec.CtfMec.CutSuccess.Success.given_chosen
#print axioms Mec.CtfMec.CutSuccess.Rewire.event_iff
#print axioms Mec.CtfMec.CutSuccess.step_earlier
#print axioms Mec.CtfMec.CutSuccess.response_solution
#print axioms Mec.CtfMec.CutSuccess.reduced_earlier
#print axioms Mec.CtfMec.CutSuccess.reduced_solution
#print axioms Mec.CtfMec.CutSuccess.Success.agree
#print axioms Mec.CtfMec.CutSuccess.Success.event_iff
#print axioms Mec.CtfMec.CutSuccess.project_assemble
#print axioms Mec.CtfMec.CutSuccess.Success.assemble_iff
#print axioms Mec.CtfMec.CutSuccess.mem_retained
#print axioms Mec.CtfMec.CutSuccess.cell_iff_fixed
#print axioms Mec.CtfMec.CutSuccess.Success.cell_iff
#print axioms Mec.CtfMec.CutSuccess.Success.pointwise
#print axioms Mec.CtfMec.CutSuccess.Success.probability
