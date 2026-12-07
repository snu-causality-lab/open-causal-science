module
public import OpenCausalScience.Graph.MoralizationExecutable

/-! # M-graphs and graphical missing at random

Tian (AISTATS 2015), "Missing at Random in Graphical Models", PMLR volume 38,
pages 977–985, [Section 3](https://proceedings.mlr.press/v38/tian15.pdf#page=3) and
[Definition 4](https://proceedings.mlr.press/v38/tian15.pdf#page=5). An m-graph is a DAG over the observed
variables `V_o`, the partially observed variables `V_m`, the latent variables
`U` and the missingness indicators `R`. Each partially observed variable has
its own indicator, and indicators have no children outside `R`.
Definition 4 (G-MAR) forbids parents in `V_m ∪ U` for every indicator.
The proof of Theorem 1, item 1, reads off the separation of `R` from
`V_m ∪ U` given `V_o`. `gmar_iff_separated` proves that this separation
is equivalent to G-MAR in every m-graph.
-/

namespace OpenCausalScience.Papers.Tian2015.MGraph

open OpenCausalScience Moralization
open Papers.KimEtAl2026.BayesBall Papers.KimEtAl2026.BayesBallCorrectness

@[expose] public section

/-- The four kinds of vertices of an m-graph. -/
inductive Role where
  | observed
  | partiallyObserved
  | latent
  | indicator
  deriving DecidableEq

/-- Tian (2015), Section 3. `response v` is the indicator `R_v` of a
partially observed variable `v`. Indicator values play no role here. -/
structure MGraph (n : Nat) where
  graph : DAG n
  role : Fin n → Role
  response : Fin n → Fin n
  response_indicator : ∀ v, role v = .partiallyObserved → role (response v) = .indicator
  response_injective : ∀ u v, role u = .partiallyObserved → role v = .partiallyObserved →
    response u = response v → u = v
  indicator_children : ∀ r v, role r = .indicator → graph.edge r v = true → role v = .indicator

namespace MGraph

variable {n : Nat} (m : MGraph n)

def observed (v : Fin n) : Bool := m.role v == .observed

def partiallyObserved (v : Fin n) : Bool := m.role v == .partiallyObserved

def latent (v : Fin n) : Bool := m.role v == .latent

def indicator (v : Fin n) : Bool := m.role v == .indicator

/-- The substantive variables `V = V_o ∪ V_m`. -/
def substantive (v : Fin n) : Bool := m.observed v || m.partiallyObserved v

theorem observed_iff (v : Fin n) : m.observed v = true ↔ m.role v = .observed := by
  simp [observed]

theorem partiallyObserved_iff (v : Fin n) :
    m.partiallyObserved v = true ↔ m.role v = .partiallyObserved := by
  simp [partiallyObserved]

theorem latent_iff (v : Fin n) : m.latent v = true ↔ m.role v = .latent := by
  simp [latent]

theorem indicator_iff (v : Fin n) : m.indicator v = true ↔ m.role v = .indicator := by
  simp [indicator]

/-- Definition 4: no variable in `V_m ∪ U` is a parent of an indicator. -/
def GMAR : Prop :=
  ∀ u r, m.graph.edge u r = true → m.role r = .indicator →
    m.role u ≠ .partiallyObserved ∧ m.role u ≠ .latent

def gmarCheck : Bool :=
  (List.finRange n).all fun u => (List.finRange n).all fun r =>
    !(m.graph.edge u r && m.indicator r) || !(m.partiallyObserved u || m.latent u)

theorem gmarCheck_iff : m.gmarCheck = true ↔ m.GMAR := by
  simp only [gmarCheck, List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
    Bool.not_eq_true', Bool.and_eq_false_iff, Bool.or_eq_false_iff, GMAR]
  constructor
  · intro h u r edge isIndicator
    rcases h u r with (absent | notIndicator) | ⟨notPartial, notLatent⟩
    · simp [edge] at absent
    · simp [indicator, isIndicator] at notIndicator
    · exact ⟨fun same => by simp [partiallyObserved, same] at notPartial,
        fun same => by simp [latent, same] at notLatent⟩
  · intro h u r
    cases edge : m.graph.edge u r
    · exact .inl (.inl rfl)
    · cases isIndicator : m.indicator r
      · exact .inl (.inr rfl)
      · obtain ⟨notPartial, notLatent⟩ := h u r edge ((m.indicator_iff r).mp isIndicator)
        exact .inr ⟨by simpa [partiallyObserved] using notPartial,
          by simpa [latent] using notLatent⟩

/-- The statement `R ⊥ (V_m ∪ U) | V_o` read as d-separation in the m-graph. -/
def responseQuery : Query m.graph :=
  ⟨m.indicator, fun v => m.partiallyObserved v || m.latent v,
    Conditioning.ofPredicate m.graph m.observed⟩

/-- A walk that leaves the indicators must take an arrow from a parent
of an indicator. Under G-MAR that parent is observed, hence conditioned,
so the walk ends there. -/
private theorem walk_ends_in_indicators_or_observed (gmar : m.GMAR)
    {s t : State (Fin n)} {visited : List (Fin n)}
    (walk : ActiveWalk (Conditioning.ofPredicate m.graph m.observed) s visited t)
    (start : m.role s.1 = .indicator) :
    m.role t.1 = .indicator ∨ m.role t.1 = .observed := by
  induction walk with
  | nil _ => exact .inl start
  | @cons s next t visited step rest ih =>
    by_cases nextRole : m.role next.1 = .indicator
    · exact ih nextRole
    · obtain ⟨move, _⟩ := step
      clear ih
      cases dir : next.2 with
      | down =>
        have edge : m.graph.edge s.1 next.1 = true := by simpa [Move, dir] using move
        exact absurd (m.indicator_children _ _ start edge) nextRole
      | up =>
        have edge : m.graph.edge next.1 s.1 = true := by simpa [Move, dir] using move
        have parentObserved : m.role next.1 = .observed := by
          obtain ⟨notPartial, notLatent⟩ := gmar _ _ edge start
          cases h : m.role next.1 <;> simp_all
        cases rest with
        | nil => exact .inr parentObserved
        | cons step' _ =>
          have turn := step'.2
          simp [OpenTurn, dir, Conditioning.ofPredicate, observed, parentObserved] at turn

/-- An arrow from `V_m ∪ U` into an indicator is an active path given `V_o`. -/
private theorem parent_connection {u r : Fin n} (edge : m.graph.edge u r = true)
    (isIndicator : m.role r = .indicator)
    (hidden : (m.partiallyObserved u || m.latent u) = true) : m.responseQuery.DConnection := by
  have uRole : m.role u = .partiallyObserved ∨ m.role u = .latent := by
    simpa [partiallyObserved, latent] using hidden
  have uOutside : m.observed u = false := by
    rcases uRole with h | h <;> simp [observed, h]
  have rOutside : m.observed r = false := by simp [observed, isIndicator]
  have distinct : r ≠ u := by
    intro same
    subst same
    rcases uRole with h | h <;> simp [isIndicator] at h
  have step : ActiveStep (Conditioning.ofPredicate m.graph m.observed) (r, .up) (u, .up) :=
    ⟨by simpa [Move] using edge, by simp [OpenTurn, Conditioning.ofPredicate, rOutside]⟩
  exact ⟨r, u, (m.indicator_iff r).mpr isIndicator, hidden, rOutside, uOutside, [u], .up,
    .cons step (.nil _), by simp [distinct]⟩

/-- G-MAR holds exactly when `V_o` d-separates `R` from `V_m ∪ U`. -/
theorem gmar_iff_separated : m.GMAR ↔ ¬ m.responseQuery.DConnection := by
  constructor
  · rintro gmar ⟨r, v, left, right, _, _, visited, arrival, walk, _⟩
    have start : m.role r = .indicator := (m.indicator_iff r).mp left
    have hidden : m.role v = .partiallyObserved ∨ m.role v = .latent := by
      simpa [responseQuery, partiallyObserved, latent] using right
    rcases m.walk_ends_in_indicators_or_observed gmar walk start with role | role <;>
      rcases hidden with h | h <;> simp [role] at h
  · intro separated u r edge isIndicator
    refine ⟨fun same => separated ?_, fun same => separated ?_⟩
    · exact m.parent_connection edge isIndicator (by simp [partiallyObserved, same])
    · exact m.parent_connection edge isIndicator (by simp [latent, same])

end MGraph

end

end OpenCausalScience.Papers.Tian2015.MGraph
