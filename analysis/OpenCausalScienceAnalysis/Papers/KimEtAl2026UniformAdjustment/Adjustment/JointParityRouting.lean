import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.JointParityBits
import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.DagLawRealization

/-!
Install a binary parity path and directed outcome suffix in the canonical
finite model of a latent projection. Each input of a report is justified by
a local noise port, a hidden fork, or a specified observed parent arrow.
-/

namespace NPAdjustment.JointParity

open CtfLean.WorldTerms NPAdjustment.FullDagRouting
open scoped Classical BigOperators

variable {Full Root : Type} {vis : Full → Prop} {g : Graph Full}
variable {Value Noise : Full → Type}

inductive Seed (vis : Full → Prop) (Noise : Full → Type) (Root : Type) where
  | local (x : Obs vis) (read : Noise x.val → Bool)
  | hidden (r : Root)

def Seed.bit (seed : Seed vis Noise Root)
    (state : CanonicalState vis Noise (fun _ : Root => Bool)) : Bool :=
  match seed with
  | .local x read => read (state.1 x)
  | .hidden r => state.2 r

inductive Header (d : Routes g vis Root) (Noise : Full → Type) (x : Obs vis) where
  | local (read : Noise x.val → Bool)
  | hidden (r : Root) (allowed : d.shared r x)

def Header.seed {d : Routes g vis Root} {x : Obs vis} :
    Header d Noise x → Seed vis Noise Root
  | .local read => .local x read
  | .hidden r _ => .hidden r

def Header.readAt {d : Routes g vis Root} {x : Obs vis} (header : Header d Noise x)
    (shared : (r : Root) → d.shared r x → Bool) (localNoise : Noise x.val) : Bool :=
  match header with
  | .local read => read localNoise
  | .hidden r allowed => shared r allowed

theorem Header.readAt_state {d : Routes g vis Root} {x : Obs vis} (header : Header d Noise x)
    (state : CanonicalState vis Noise (fun _ : Root => Bool)) :
    header.readAt (fun r _ => state.2 r) (state.1 x) = header.seed.bit state := by
  cases header <;> rfl

/-- A report can read its local or shared bit. It can also read the first
report's bit where the first report is its observed directed parent. -/
inductive Port (d : Routes g vis Root) (Noise : Full → Type) (first x : Obs vis)
    (head : Seed vis Noise Root) : Seed vis Noise Root → Type where
  | local (read : Noise x.val → Bool) : Port d Noise first x head (.local x read)
  | hidden (r : Root) (allowed : d.shared r x) : Port d Noise first x head (.hidden r)
  | firstParent (allowed : d.directed first x) : Port d Noise first x head head

def Port.readAt {d : Routes g vis Root} {first x : Obs vis} {head seed : Seed vis Noise Root}
    (port : Port d Noise first x head seed) (decode : Value first.val → Bool)
    (parents : (p : Obs vis) → d.directed p x → Value p.val)
    (shared : (r : Root) → d.shared r x → Bool) (localNoise : Noise x.val) : Bool :=
  match port with
  | .local read => read localNoise
  | .hidden r allowed => shared r allowed
  | .firstParent allowed => decode (parents first allowed)

theorem Port.readAt_state {d : Routes g vis Root} {first x : Obs vis}
    {head seed : Seed vis Noise Root} (port : Port d Noise first x head seed)
    (decode : Value first.val → Bool) (row : (p : Obs vis) → Value p.val)
    (state : CanonicalState vis Noise (fun _ : Root => Bool))
    (firstCorrect : decode (row first) = head.bit state) :
    port.readAt decode (fun p _ => row p) (fun r _ => state.2 r) (state.1 x) =
      seed.bit state := by
  cases port <;> first | rfl | exact firstCorrect

/-- The positive-length bidirected cases use hidden inputs at the successive
reports. A directed first edge uses the first reporter as a parent port.
The direct-parent case has no successive reports and uses that port at the
start of the outcome suffix. -/
structure Layout (d : Routes g vis Root) (Noise : Full → Type) (n m : Nat) where
  reporter : Fin (n + 1) → Obs vis
  suffix : Fin (m + 1) → Obs vis
  distinct : Function.Injective (Sum.elim reporter suffix)
  header : Header d Noise (reporter 0)
  seed : Fin n → Seed vis Noise Root
  previous : ∀ i : Fin n, Port d Noise (reporter 0) (reporter i.succ) header.seed
    (Fin.cases header.seed seed i.castSucc)
  next : ∀ i : Fin n, Port d Noise (reporter 0) (reporter i.succ) header.seed (seed i)
  finish : Port d Noise (reporter 0) (suffix 0) header.seed
    (Fin.cases header.seed seed (Fin.last n))
  copy : ∀ i : Fin m, d.directed (suffix i.castSucc) (suffix i.succ)

variable {d : Routes g vis Root} {n m : Nat}

def Layout.bits (layout : Layout d Noise n m)
    (state : CanonicalState vis Noise (fun _ : Root => Bool)) : Bits n :=
  fun i =>
    let seed : Seed vis Noise Root := Fin.cases layout.header.seed layout.seed i
    seed.bit state

theorem report_zero {n : Nat} (b : Bits n) : reports b 0 = b 0 :=
  stream_fin b 0

theorem report_succ {n : Nat} (b : Bits n) (i : Fin n) :
    reports b i.succ = Bool.xor (b i.castSucc) (b i.succ) := by
  change Bool.xor (stream b i.val) (stream b (i.val + 1)) = _
  rw [show stream b i.val = b i.castSucc from stream_fin b i.castSucc,
    show stream b (i.val + 1) = b i.succ from stream_fin b i.succ]

abbrev Update (d : Routes g vis Root) (Value Noise : Full → Type) (x : Obs vis) :=
  ((p : Obs vis) → d.directed p x → Value p.val) →
  ((r : Root) → d.shared r x → Bool) → Noise x.val → Value x.val

noncomputable def routedUpdate {Key : Type}
    (site : Key → Obs vis) (selected : (k : Key) → Update d Value Noise (site k))
    (fallback : (x : Obs vis) → Noise x.val → Value x.val) (x : Obs vis) :
    Update d Value Noise x :=
  if h : ∃ k, site k = x then
    (Classical.choose_spec h) ▸ selected (Classical.choose h)
  else fun _ _ localNoise => fallback x localNoise

theorem routedUpdate_at {Key : Type} {site : Key → Obs vis} (distinct : Function.Injective site)
    (selected : (k : Key) → Update d Value Noise (site k))
    (fallback : (x : Obs vis) → Noise x.val → Value x.val) (k : Key) :
    routedUpdate site selected fallback (site k) = selected k := by
  classical
  let h : ∃ i, site i = site k := ⟨k, rfl⟩
  rw [routedUpdate, dite_eq_left h]
  have he : Classical.choose h = k := distinct (Classical.choose_spec h)
  have castSelected (j : Key) (same : j = k) (p : site j = site k) :
      p ▸ selected j = selected k := by
    subst j
    rfl
  exact castSelected _ he _

theorem routedUpdate_other {Key : Type}
    (site : Key → Obs vis) (selected : (k : Key) → Update d Value Noise (site k))
    (fallback : (x : Obs vis) → Noise x.val → Value x.val) (x : Obs vis)
    (outside : ∀ k, site k ≠ x) :
    routedUpdate site selected fallback x = fun _ _ localNoise => fallback x localNoise :=
  dite_eq_right (fun h => outside (Classical.choose h) (Classical.choose_spec h))

noncomputable def Layout.program (layout : Layout d Noise n m)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool) :
    (k : Fin (n + 1) ⊕ Fin (m + 1)) → Update d Value Noise (Sum.elim layout.reporter layout.suffix k)
  | .inl i => Fin.cases
      (fun _ shared localNoise => encode _ (layout.header.readAt shared localNoise))
      (fun i parents shared localNoise => encode _ (Bool.xor
        ((layout.previous i).readAt (decode _) parents shared localNoise)
        ((layout.next i).readAt (decode _) parents shared localNoise))) i
  | .inr i => Fin.cases
      (fun parents shared localNoise => encode _
        (layout.finish.readAt (decode _) parents shared localNoise))
      (fun i parents _ _ => encode _
        (decode (layout.suffix i.castSucc) (parents _ (layout.copy i)))) i

noncomputable def Layout.model (layout : Layout d Noise n m)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (fallback : (x : Obs vis) → Noise x.val → Value x.val) :
    Canonical d Value Noise (fun _ : Root => Bool) where
  mechanism := routedUpdate (Sum.elim layout.reporter layout.suffix) (layout.program encode decode) fallback

theorem Layout.factual_header (layout : Layout d Noise n m)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (fallback : (x : Obs vis) → Noise x.val → Value x.val)
    (state : CanonicalState vis Noise (fun _ : Root => Bool)) :
    runHard (layout.model encode decode fallback).toModel state (fun _ => none) (layout.reporter 0) =
      encode _ (layout.header.seed.bit state) := by
  rw [runHard.eq_def]
  change (layout.model encode decode fallback).mechanism _
    (fun p _ => runHard (layout.model encode decode fallback).toModel state (fun _ => none) p)
    (fun r _ => state.2 r) (state.1 _) = _
  simp only [Layout.model]
  have step := routedUpdate_at layout.distinct (layout.program encode decode) fallback (.inl 0)
  simp only [Sum.elim_inl] at step
  rw [step]
  exact congrArg (encode _) (layout.header.readAt_state state)

theorem Layout.factual_other (layout : Layout d Noise n m)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (fallback : (x : Obs vis) → Noise x.val → Value x.val)
    (state : CanonicalState vis Noise (fun _ : Root => Bool)) (x : Obs vis)
    (outside : ∀ k, Sum.elim layout.reporter layout.suffix k ≠ x) :
    runHard (layout.model encode decode fallback).toModel state (fun _ => none) x =
      fallback x (state.1 x) := by
  rw [runHard.eq_def]
  change (layout.model encode decode fallback).mechanism _
    (fun p _ => runHard (layout.model encode decode fallback).toModel state (fun _ => none) p)
    (fun r _ => state.2 r) (state.1 _) = _
  simp only [Layout.model]
  rw [routedUpdate_other _ _ _ _ outside]

theorem Layout.factual_report (layout : Layout d Noise n m)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (fallback : (x : Obs vis) → Noise x.val → Value x.val)
    (state : CanonicalState vis Noise (fun _ : Root => Bool)) (i : Fin (n + 1)) :
    runHard (layout.model encode decode fallback).toModel state (fun _ => none) (layout.reporter i) =
      encode _ (reports (layout.bits state) i) := by
  let row := fun p => runHard (layout.model encode decode fallback).toModel state (fun _ => none) p
  have firstCorrect : decode (layout.reporter 0) (row (layout.reporter 0)) =
      layout.header.seed.bit state := by
    rw [show row (layout.reporter 0) = encode _ (layout.header.seed.bit state) from
      layout.factual_header encode decode fallback state, encoded]
  refine Fin.cases ?_ (fun i => ?_) i
  · rw [report_zero]
    simpa only [Layout.bits, Fin.cases_zero] using layout.factual_header encode decode fallback state
  · rw [report_succ, runHard.eq_def]
    change (layout.model encode decode fallback).mechanism _
      (fun p _ => row p) (fun r _ => state.2 r) (state.1 _) = _
    simp only [Layout.model]
    have step := routedUpdate_at layout.distinct (layout.program encode decode) fallback (.inl i.succ)
    simp only [Sum.elim_inl] at step
    rw [step]
    simp only [Layout.program, Fin.cases_succ]
    rw [(layout.previous i).readAt_state _ row state firstCorrect,
      (layout.next i).readAt_state _ row state firstCorrect]
    simp only [Layout.bits, Fin.cases_succ, Sum.elim_inl]

theorem Layout.factual_suffix (layout : Layout d Noise n m)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (encoded : ∀ x b, decode x (encode x b) = b)
    (fallback : (x : Obs vis) → Noise x.val → Value x.val)
    (state : CanonicalState vis Noise (fun _ : Root => Bool)) (i : Fin (m + 1)) :
    runHard (layout.model encode decode fallback).toModel state (fun _ => none) (layout.suffix i) =
      encode _ (layout.bits state (Fin.last n)) := by
  let row := fun p => runHard (layout.model encode decode fallback).toModel state (fun _ => none) p
  have firstCorrect : decode (layout.reporter 0) (row (layout.reporter 0)) =
      layout.header.seed.bit state := by
    rw [show row (layout.reporter 0) = encode _ (layout.header.seed.bit state) from
      layout.factual_header encode decode fallback state, encoded]
  induction i using Fin.induction with
  | zero =>
    rw [runHard.eq_def]
    change (layout.model encode decode fallback).mechanism _
      (fun p _ => row p) (fun r _ => state.2 r) (state.1 _) = _
    simp only [Layout.model]
    have step := routedUpdate_at layout.distinct (layout.program encode decode) fallback (.inr 0)
    simp only [Sum.elim_inr] at step
    rw [step]
    simp only [Layout.program, Fin.cases_zero]
    exact congrArg (encode (layout.suffix 0)) (layout.finish.readAt_state _ row state firstCorrect)
  | succ i ih =>
    rw [runHard.eq_def]
    change (layout.model encode decode fallback).mechanism _
      (fun p _ => row p) (fun r _ => state.2 r) (state.1 _) = _
    simp only [Layout.model]
    have step := routedUpdate_at layout.distinct (layout.program encode decode) fallback (.inr i.succ)
    simp only [Sum.elim_inr] at step
    rw [step]
    simp only [Layout.program, Fin.cases_succ, row, ih, encoded, Sum.elim_inr]

variable [Fintype Full] [DecidableEq Full] [Fintype Root] [Fintype (Obs vis)]

/-- Equality of actual observed weighted event masses after every selected
binary input has been routed through its actual full-graph latent fork. -/
theorem routed_event_mass (w : BidirectedWitnesses g vis Root)
    (layout : Layout (projectionRoutes w) Noise n m)
    (encode : (x : Obs vis) → Bool → Value x.val) (decode : (x : Obs vis) → Value x.val → Bool)
    (fallback : (x : Obs vis) → Noise x.val → Value x.val)
    {Weight : Type} [CommMonoid Weight] [AddCommMonoid Weight]
    (weight : (q : Token vis Root) → Message vis Noise (fun _ : Root => Bool) q → Weight)
    (event : ((x : Obs vis) → Value x.val) → Prop)
    [Fintype (CanonicalState vis Noise (fun _ : Root => Bool))]
    [Fintype ((x : Full) → FullNoise (projectionRoutes w) Noise (fun _ : Root => Bool) x)] :
    (∑ noise : (x : Full) → FullNoise (projectionRoutes w) Noise (fun _ : Root => Bool) x,
      if event (observedOutput (layout.model encode decode fallback) noise (fun _ => none)) then
        ∏ x, fullNoiseWeight (projectionRoutes w) weight x (noise x)
      else 0) =
    (∑ state : CanonicalState vis Noise (fun _ : Root => Bool),
      if event (runHard (layout.model encode decode fallback).toModel state (fun _ => none)) then
        ∏ q, weight q (sourceNoise state q)
      else 0) :=
  projection_realization_mass w (layout.model encode decode fallback) (fun _ => none) weight event

end NPAdjustment.JointParity

#print axioms NPAdjustment.JointParity.Layout.factual_header
#print axioms NPAdjustment.JointParity.Layout.factual_other
#print axioms NPAdjustment.JointParity.Layout.factual_report
#print axioms NPAdjustment.JointParity.Layout.factual_suffix
#print axioms NPAdjustment.JointParity.routed_event_mass
