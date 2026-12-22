import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.WorldTerms
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum

/-!
Constructive finite lifting step of the NP adjustment manuscript's fixed full-DAG
realization lemma. A message follows a directed path all of whose vertices after
the source are hidden. An observed mechanism reads the messages at incoming
parents; no relay has access to another node's noises. Shared root coordinates
are grouped by their chosen hidden apices. No disjointness of paths is assumed.
-/

namespace NPAdjustment.FullDagRouting

open CtfLean.WorldTerms
open scoped Classical

variable {Full Root : Type} {vis : Full → Prop} {g : Graph Full}

abbrev Obs (vis : Full → Prop) := Subtype vis

inductive Reach (g : Graph Full) (vis : Full → Prop) (source : Full) : Full → Prop
  | origin : Reach g vis source source
  | extend {p x} : Reach g vis source p → g.parent p x → ¬ vis x → Reach g vis source x

theorem Reach.rank_le {s x : Full} (h : Reach g vis s x) : g.rank s ≤ g.rank x := by
  induction h with
  | origin => exact Nat.le_refl _
  | extend _ edge _ ih => exact Nat.le_trans ih (Nat.le_of_lt (g.parentBefore edge))

theorem Reach.source_of_visible {s x : Full} (h : Reach g vis s x) (hx : vis x) : s = x := by
  cases h with
  | origin => rfl
  | extend _ _ hh => exact (hh hx).elim

theorem Reach.has_parent {s x : Full} (h : Reach g vis s x) (hne : s ≠ x) :
    ∃ p, g.parent p x ∧ Reach g vis s p := by
  cases h with
  | origin => exact (hne rfl).elim
  | extend hp edge _ => exact ⟨_, edge, hp⟩

def Arrives (g : Graph Full) (vis : Full → Prop) (source target : Full) : Prop :=
  ∃ p, g.parent p target ∧ Reach g vis source p

theorem Arrives.rank_lt {s x : Full} (h : Arrives g vis s x) : g.rank s < g.rank x := by
  obtain ⟨_, hp, hr⟩ := h
  exact Nat.lt_of_le_of_lt hr.rank_le (g.parentBefore hp)

/-- Canonical directed and shared-root ports, with their actual full-DAG routes.
For one shared root, its reach witnesses to two observed endpoints are the two
arms of a hidden fork with common apex. -/
structure Routes (g : Graph Full) (vis : Full → Prop) (Root : Type) where
  directed : Obs vis → Obs vis → Prop
  shared : Root → Obs vis → Prop
  apex : Root → Full
  apex_hidden : ∀ r, ¬ vis (apex r)
  directed_route : ∀ {p x}, directed p x → Arrives g vis p.val x.val
  shared_route : ∀ {r x}, shared r x → Arrives g vis (apex r) x.val

def Routes.projectedGraph (d : Routes g vis Root) : Graph (Obs vis) where
  parent := d.directed
  rank x := g.rank x.val
  parentBefore h := (d.directed_route h).rank_lt

variable {Value Noise : Full → Type} {RootValue : Root → Type}

structure Canonical (d : Routes g vis Root) (Value Noise : Full → Type)
    (RootValue : Root → Type) where
  mechanism : (x : Obs vis) →
    ((p : Obs vis) → d.directed p x → Value p.val) →
    ((r : Root) → d.shared r x → RootValue r) →
    Noise x.val → Value x.val

abbrev CanonicalState (vis : Full → Prop) (Noise : Full → Type) (RootValue : Root → Type) :=
  ((x : Obs vis) → Noise x.val) × ((r : Root) → RootValue r)

def Canonical.toModel {d : Routes g vis Root} (m : Canonical d Value Noise RootValue) :
    Model (fun x : Obs vis => Value x.val) (CanonicalState vis Noise RootValue)
      d.projectedGraph where
  mechanism x state parents :=
    m.mechanism x parents (fun r _ => state.2 r) (state.1 x)

abbrev Token (vis : Full → Prop) (Root : Type) := Sum (Obs vis) Root

def source (d : Routes g vis Root) : Token vis Root → Full
  | .inl p => p.val
  | .inr r => d.apex r

def Message (vis : Full → Prop) (Value : Full → Type) (RootValue : Root → Type) :
    Token vis Root → Type
  | .inl p => Value p.val
  | .inr r => RootValue r

abbrev Slot (d : Routes g vis Root) (x : Full) :=
  {q : Token vis Root // Reach g vis (source d q) x}

abbrev TupleAt (d : Routes g vis Root) (Value : Full → Type) (RootValue : Root → Type)
    (x : Full) := (q : Slot d x) → Message vis Value RootValue q.val

abbrev NoiseAt (d : Routes g vis Root) (RootValue : Root → Type) (x : Full) :=
  (r : {r : Root // d.apex r = x}) → RootValue r.val

noncomputable def FullValue (d : Routes g vis Root) (Value : Full → Type)
    (RootValue : Root → Type) (x : Full) : Type :=
  if vis x then Value x else TupleAt d Value RootValue x

noncomputable def FullNoise (d : Routes g vis Root) (Noise : Full → Type)
    (RootValue : Root → Type) (x : Full) : Type :=
  if vis x then Noise x else NoiseAt d RootValue x

theorem fullValue_visible (d : Routes g vis Root) (x : Full) (h : vis x) :
    FullValue d Value RootValue x = Value x := ite_eq_left h

theorem fullValue_hidden (d : Routes g vis Root) (x : Full) (h : ¬ vis x) :
    FullValue d Value RootValue x = TupleAt d Value RootValue x := ite_eq_right h

theorem fullNoise_visible (d : Routes g vis Root) (x : Full) (h : vis x) :
    FullNoise d Noise RootValue x = Noise x := ite_eq_left h

theorem fullNoise_hidden (d : Routes g vis Root) (x : Full) (h : ¬ vis x) :
    FullNoise d Noise RootValue x = NoiseAt d RootValue x := ite_eq_right h

noncomputable def groupNoise (d : Routes g vis Root)
    (state : CanonicalState vis Noise RootValue) :
    (x : Full) → FullNoise d Noise RootValue x :=
  fun x => if h : vis x then cast (fullNoise_visible d x h).symm (state.1 ⟨x, h⟩)
    else cast (fullNoise_hidden d x h).symm (fun r => state.2 r.val)

theorem groupNoise_visible (d : Routes g vis Root) (state : CanonicalState vis Noise RootValue)
    (x : Full) (h : vis x) :
    cast (fullNoise_visible d x h) (groupNoise d state x) = state.1 ⟨x, h⟩ := by
  simp [groupNoise, h]

theorem groupNoise_hidden (d : Routes g vis Root) (state : CanonicalState vis Noise RootValue)
    (x : Full) (h : ¬ vis x) (r : {r // d.apex r = x}) :
    (cast (fullNoise_hidden d x h) (groupNoise d state x)) r = state.2 r.val := by
  simp [groupNoise, h]

/-- Recover the original observed noises and canonical roots from their site tuples. -/
noncomputable def ungroupNoise (d : Routes g vis Root)
    (grouped : (x : Full) → FullNoise d Noise RootValue x) :
    CanonicalState vis Noise RootValue :=
  (fun o => cast (fullNoise_visible d o.val o.property) (grouped o.val),
    fun r => (cast (fullNoise_hidden d (d.apex r) (d.apex_hidden r)) (grouped (d.apex r)))
      ⟨r, rfl⟩)

theorem ungroup_group (d : Routes g vis Root) (state : CanonicalState vis Noise RootValue) :
    ungroupNoise d (groupNoise d state) = state := by
  apply Prod.ext
  · funext o
    exact groupNoise_visible d state o.val o.property
  · funext r
    exact groupNoise_hidden d state (d.apex r) (d.apex_hidden r) ⟨r, rfl⟩

theorem group_ungroup (d : Routes g vis Root)
    (grouped : (x : Full) → FullNoise d Noise RootValue x) :
    groupNoise d (ungroupNoise d grouped) = grouped := by
  funext x
  by_cases hx : vis x
  · have hv := groupNoise_visible d (ungroupNoise d grouped) x hx
    let he : FullNoise d Noise RootValue x = Noise x := fullNoise_visible d x hx
    have hc := congrArg (cast he.symm) hv
    simpa only [ungroupNoise, cast_cast, cast_eq] using hc
  · have hh : cast (fullNoise_hidden d x hx) (groupNoise d (ungroupNoise d grouped) x) =
        cast (fullNoise_hidden d x hx) (grouped x) := by
      funext r
      rw [groupNoise_hidden d (ungroupNoise d grouped) x hx r]
      obtain ⟨r, same⟩ := r
      subst x
      rfl
    let he : FullNoise d Noise RootValue x = NoiseAt d RootValue x := fullNoise_hidden d x hx
    have hc := congrArg (cast he.symm) hh
    simpa only [cast_cast, cast_eq] using hc

/-- Adjacent exogenous tuples are only a regrouping of disjoint input coordinates. -/
noncomputable def noiseGrouping (d : Routes g vis Root) :
    CanonicalState vis Noise RootValue ≃ ((x : Full) → FullNoise d Noise RootValue x) where
  toFun := groupNoise d
  invFun := ungroupNoise d
  left_inv := ungroup_group d
  right_inv := group_ungroup d

noncomputable def rootColumn (d : Routes g vis Root) (x : Full) (h : ¬ vis x)
    (q : Token vis Root) (same : source d q = x) (noise : FullNoise d Noise RootValue x) :
    Message vis Value RootValue q :=
  match q with
  | .inl p => False.elim (h (same ▸ p.property))
  | .inr r => (cast (fullNoise_hidden d x h) noise) ⟨r, same⟩

def expectedMessage (state : CanonicalState vis Noise RootValue)
    (observed : (x : Obs vis) → Value x.val) :
    (q : Token vis Root) → Message vis Value RootValue q
  | .inl p => observed p
  | .inr r => state.2 r

theorem rootColumn_groupNoise (d : Routes g vis Root) (state : CanonicalState vis Noise RootValue)
    (observed : (x : Obs vis) → Value x.val) (x : Full) (h : ¬ vis x)
    (q : Token vis Root) (same : source d q = x) :
    rootColumn d x h q same (groupNoise d state x) = expectedMessage state observed q := by
  cases q with
  | inl p => exact (h (same ▸ p.property)).elim
  | inr r => exact groupNoise_hidden d state x h ⟨r, same⟩

noncomputable def readVisible (d : Routes g vis Root) (x : Full) (h : vis x)
    (value : FullValue d Value RootValue x) :
    (q : Token vis Root) → Reach g vis (source d q) x → Message vis Value RootValue q
  | .inl _p, route =>
      cast (congrArg Value (route.source_of_visible h).symm)
        (cast (fullValue_visible d x h) value)
  | .inr r, route =>
      have he : d.apex r = x := route.source_of_visible h
      False.elim (d.apex_hidden r (he.symm ▸ h))

noncomputable def readAt (d : Routes g vis Root) (x : Full) (q : Slot d x)
    (value : FullValue d Value RootValue x) : Message vis Value RootValue q.val :=
  if h : vis x then readVisible d x h value q.val q.property
  else (cast (fullValue_hidden d x h) value) q

abbrev FullParents (d : Routes g vis Root) (Value : Full → Type)
    (RootValue : Root → Type) (x : Full) :=
  (p : Full) → g.parent p x → FullValue d Value RootValue p

noncomputable def predecessor (_d : Routes g vis Root) {s x : Full}
    (h : Reach g vis s x) (hne : s ≠ x) :
    {p : Full // g.parent p x ∧ Reach g vis s p} :=
  ⟨Classical.choose (h.has_parent hne), Classical.choose_spec (h.has_parent hne)⟩

noncomputable def entrance (_d : Routes g vis Root) {s x : Full}
    (h : Arrives g vis s x) :
    {p : Full // g.parent p x ∧ Reach g vis s p} :=
  ⟨Classical.choose h, Classical.choose_spec h⟩

noncomputable def readEntrance (d : Routes g vis Root) {x : Full}
    (q : Token vis Root) (h : Arrives g vis (source d q) x)
    (parents : FullParents d Value RootValue x) : Message vis Value RootValue q :=
  let p := entrance d h
  readAt d p.val ⟨q, p.property.2⟩ (parents p.val p.property.1)

noncomputable def hiddenUpdate (d : Routes g vis Root) (x : Full) (hx : ¬ vis x)
    (noise : FullNoise d Noise RootValue x)
    (parents : FullParents d Value RootValue x) : TupleAt d Value RootValue x :=
  fun q =>
    if same : source d q.val = x then rootColumn d x hx q.val same noise
    else
      let p := predecessor d q.property same
      readAt d p.val ⟨q.val, p.property.2⟩ (parents p.val p.property.1)

noncomputable def observedUpdate {d : Routes g vis Root}
    (m : Canonical d Value Noise RootValue) (x : Obs vis)
    (noise : FullNoise d Noise RootValue x.val)
    (parents : FullParents d Value RootValue x.val) : Value x.val :=
  m.mechanism x
    (fun p route => readEntrance d (.inl p) (d.directed_route route) parents)
    (fun root route => readEntrance d (.inr root) (d.shared_route route) parents)
    (cast (fullNoise_visible d x.val x.property) noise)

/-- The mechanism reads the local noise payload and graph parents only. -/
noncomputable def fullMechanism {d : Routes g vis Root}
    (m : Canonical d Value Noise RootValue) (x : Full)
    (noise : FullNoise d Noise RootValue x)
    (parents : FullParents d Value RootValue x) : FullValue d Value RootValue x :=
  if h : vis x then
    cast (fullValue_visible d x h).symm (observedUpdate m ⟨x, h⟩ noise parents)
  else cast (fullValue_hidden d x h).symm (hiddenUpdate d x h noise parents)

noncomputable def fullModel {d : Routes g vis Root} (m : Canonical d Value Noise RootValue) :
    Model (FullValue d Value RootValue) ((x : Full) → FullNoise d Noise RootValue x) g where
  mechanism x grouped := fullMechanism m x (grouped x)

noncomputable def fullHard (d : Routes g vis Root)
    (hard : HardIntervention (fun x : Obs vis => Value x.val)) :
    HardIntervention (FullValue d Value RootValue) :=
  fun x => if h : vis x then (hard ⟨x, h⟩).map (cast (fullValue_visible d x h).symm) else none

theorem readAt_visible_eq (d : Routes g vis Root) (x : Full) (h : vis x)
    (q : Slot d x) (v : Value x) (state : CanonicalState vis Noise RootValue)
    (observed : (x : Obs vis) → Value x.val) (agree : v = observed ⟨x, h⟩) :
    readAt d x q (cast (fullValue_visible d x h).symm v) =
      expectedMessage state observed q.val := by
  obtain ⟨q, route⟩ := q
  cases q with
  | inl p =>
      have he : p.val = x := route.source_of_visible h
      subst x
      simp only [readAt, dite_eq_left h, readVisible, expectedMessage, cast_cast, cast_eq]
      change v = observed p
      exact agree
  | inr r =>
      have he : d.apex r = x := route.source_of_visible h
      exact (d.apex_hidden r (he.symm ▸ h)).elim

/--
Rank induction simultaneously preserves each observed output and every available
hidden coordinate. One tuple can carry all signals without path-disjointness.
-/
theorem all_relay_messages {d : Routes g vis Root} (m : Canonical d Value Noise RootValue)
    (state : CanonicalState vis Noise RootValue)
    (hard : HardIntervention (fun x : Obs vis => Value x.val))
    (x : Full) (q : Slot d x) :
    readAt d x q (runHard (fullModel m) (groupNoise d state) (fullHard d hard) x) =
      expectedMessage state (runHard m.toModel state hard) q.val := by
  let full := runHard (fullModel m) (groupNoise d state) (fullHard d hard)
  let observed := runHard m.toModel state hard
  change readAt d x q (full x) = expectedMessage state observed q.val
  revert q
  refine (InvImage.wf g.rank Nat.lt_wfRel.wf).induction
    (C := fun x => ∀ q : Slot d x, readAt d x q (full x) = expectedMessage state observed q.val)
    x ?_
  intro x ih q
  change readAt d x q (runHard (fullModel m) (groupNoise d state) (fullHard d hard) x) =
    expectedMessage state observed q.val
  rw [runHard.eq_def (fullModel m) (groupNoise d state) (fullHard d hard) x]
  simp only [fullModel]
  by_cases hx : vis x
  · let ox : Obs vis := ⟨x, hx⟩
    have hfull : fullHard (RootValue := RootValue) d hard x = (hard ox).map (cast (fullValue_visible d x hx).symm) := by
      simp [fullHard, hx, ox]
    rw [hfull]
    cases hhard : hard ox with
    | some v =>
        simp only [Option.map_some]
        apply readAt_visible_eq d x hx q v state observed
        change v = runHard m.toModel state hard ox
        rw [runHard.eq_def m.toModel state hard ox, hhard]
    | none =>
        simp only [Option.map_none]
        unfold fullMechanism
        rw [dite_eq_left hx]
        apply readAt_visible_eq d x hx q _ state observed
        change observedUpdate m ox (groupNoise d state x) (fun p _ => full p) =
          runHard m.toModel state hard ox
        rw [runHard.eq_def m.toModel state hard ox, hhard]
        unfold observedUpdate
        rw [groupNoise_visible d state x hx]
        change m.mechanism ox _ _ _ =
          m.mechanism ox (fun p _ => observed p) (fun r _ => state.2 r) (state.1 ox)
        congr 1
        · funext p route
          let dest := entrance d (d.directed_route route)
          exact ih dest.val (g.parentBefore dest.property.1) ⟨.inl p, dest.property.2⟩
        · funext r route
          let dest := entrance d (d.shared_route route)
          exact ih dest.val (g.parentBefore dest.property.1) ⟨.inr r, dest.property.2⟩
  · have hfull : fullHard (RootValue := RootValue) d hard x = none := by simp [fullHard, hx]
    rw [hfull]
    simp only [fullMechanism, dite_eq_right hx, readAt, cast_cast, cast_eq]
    by_cases same : source d q.val = x
    · simp only [hiddenUpdate, dite_eq_left same]
      exact rootColumn_groupNoise d state observed x hx q.val same
    · simp only [hiddenUpdate, dite_eq_right same]
      let prev := predecessor d q.property same
      exact ih prev.val (g.parentBefore prev.property.1) ⟨q.val, prev.property.2⟩

/-- Preserves observational and every observed hard-interventional response, at
every independent-root state before grouping. -/
theorem preserves_observed_hard {d : Routes g vis Root} (m : Canonical d Value Noise RootValue)
    (state : CanonicalState vis Noise RootValue)
    (hard : HardIntervention (fun x : Obs vis => Value x.val)) (x : Obs vis) :
    cast (fullValue_visible d x.val x.property)
      (runHard (fullModel m) (groupNoise d state) (fullHard d hard) x.val) =
        runHard m.toModel state hard x := by
  obtain ⟨x, hx⟩ := x
  have he := all_relay_messages m state hard x ⟨.inl ⟨x, hx⟩, .origin⟩
  simp only [readAt, dite_eq_left hx, readVisible, expectedMessage] at he
  exact he

/-- The observed output of a full evaluation, after reading off the observed values. -/
noncomputable def observedOutput {d : Routes g vis Root}
    (m : Canonical d Value Noise RootValue)
    (grouped : (x : Full) → FullNoise d Noise RootValue x)
    (hard : HardIntervention (fun x : Obs vis => Value x.val)) :
    (x : Obs vis) → Value x.val :=
  fun x => cast (fullValue_visible d x.val x.property)
    (runHard (fullModel m) grouped (fullHard d hard) x.val)

/-- Every finite weighted exogenous enumeration yields the same observed rows
and weights in the two models, under any one observed intervention. -/
theorem preserves_weighted_observed_rows {d : Routes g vis Root} {Weight : Type}
    (m : Canonical d Value Noise RootValue)
    (states : List (CanonicalState vis Noise RootValue × Weight))
    (hard : HardIntervention (fun x : Obs vis => Value x.val)) :
    states.map (fun sw => (observedOutput m (groupNoise d sw.1) hard, sw.2)) =
      states.map (fun sw => (runHard m.toModel sw.1 hard, sw.2)) := by
  induction states with
  | nil => rfl
  | cons sw rest ih =>
      have he : observedOutput m (groupNoise d sw.1) hard = runHard m.toModel sw.1 hard :=
        funext (preserves_observed_hard m sw.1 hard)
      simp only [List.map_cons, he, ih]

/-- Finiteness of each unrestricted hidden tuple uses only finite sources. -/
theorem tuple_finite (d : Routes g vis Root) (x : Full)
    [Finite Full] [Finite Root] [∀ x, Finite (Value x)] [∀ r, Finite (RootValue r)] :
    Finite (TupleAt d Value RootValue x) := by
  classical
  let _ : Fintype (Obs vis) := Fintype.ofFinite _
  let _ : Fintype Root := Fintype.ofFinite _
  let _ : Fintype (Slot d x) := Fintype.ofFinite _
  let _ (t : Slot d x) : Fintype (Message vis Value RootValue t.val) := by
    rcases t with ⟨q, _⟩
    cases q with
    | inl p => exact Fintype.ofFinite (Value p.val)
    | inr r => exact Fintype.ofFinite (RootValue r)
  exact Finite.of_fintype (TupleAt d Value RootValue x)

#print axioms noiseGrouping
#print axioms all_relay_messages
#print axioms preserves_observed_hard
#print axioms preserves_weighted_observed_rows
#print axioms tuple_finite

end NPAdjustment.FullDagRouting
