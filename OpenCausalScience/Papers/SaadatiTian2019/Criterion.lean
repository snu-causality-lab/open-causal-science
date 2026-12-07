module
public import OpenCausalScience.Papers.CorreaTianBareinboim2018.Criterion

/-! # The m-adjustment criterion, mathematical version

Saadati and Tian, "Adjustment Criteria for Recovering Causal Effects from
Missing Data", ECML PKDD 2019, camera-ready version,
[Definition 8](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=10).
An m-graph adds an indicator `R_V` for every partially observed variable `V`.
Indicators are never parents of substantive variables. Edges are those of a
mixed graph, so bidirected edges may stand for latent common causes.

With `W = V_m ∩ (X ∪ Y ∪ Z)`, Definition 8 asks for
(a) `Z ∩ D_pcp(X, Y) = ∅`, (b) `(Y ⊥ X | Z, R_W)` in the proper back-door
graph, (c) `(Y ⊥ R_W | X)` in `G_{\overline X}` and (d)
`((X ∩ An(R_W)) ⊥ Y)` in `G_{\underline X}`, where
`D_pcp(X, Y) = De((De(X)_{G_{\overline X}} \ X) ∩ An(Y)_{G_{\overline X}})`.
Separation is m-separation by simple active paths. `criterion_iff`
proves that the executable test decides the criterion.
-/

namespace OpenCausalScience.Papers.SaadatiTian2019.Criterion

open OpenCausalScience
open PerkovicEtAl2018.MixedBackDoor (deleteDirected)
open CorreaTianBareinboim2018.Criterion (properBackdoor)

@[expose] public section

variable {n : Nat}

/-- The three kinds of vertices of an m-graph in Section 2. -/
inductive Role where
  | observed
  | partiallyObserved
  | indicator
  deriving DecidableEq

/-- `response v` is the indicator `R_v` of a partially observed `v`. -/
structure MGraph (n : Nat) where
  graph : MixedGraph n
  role : Fin n → Role
  response : Fin n → Fin n
  response_indicator : ∀ v, role v = .partiallyObserved → role (response v) = .indicator
  response_injective : ∀ u v, role u = .partiallyObserved → role v = .partiallyObserved →
    response u = response v → u = v
  indicator_not_parent : ∀ r v, role r = .indicator → graph.edge r false v true = true →
    role v = .indicator

/-- `G_{\overline X}`: delete every edge with an arrowhead at `X`. -/
def cutIncoming (G : MixedGraph n) (x : Fin n → Bool) : MixedGraph n where
  edge u a v b := G.edge u a v b && !(a && x u) && !(b && x v)
  symmetric u a v b := by
    rw [G.symmetric u a v b]
    cases G.edge v b u a <;> cases a <;> cases b <;> cases x u <;> cases x v <;> rfl
  loop_free u a b := by simp [G.loop_free]
  no_arrow_of_undirected := by
    intro u v w mark undirected
    have original : G.edge u false v false = true := by
      simp only [Bool.and_eq_true] at undirected
      exact undirected.1.1
    simp [G.no_arrow_of_undirected original]

/-- `G_{\underline X}`: delete every directed edge out of `X`. -/
def cutOutgoing (G : MixedGraph n) (x : Fin n → Bool) : MixedGraph n :=
  deleteDirected G (fun u _ => x u)

/-- A mixed graph whose edges are the listed arrows. -/
def directedGraph (arrows : List (Fin n × Fin n)) (noLoop : ∀ u, arrows.contains (u, u) = false) :
    MixedGraph n where
  edge u a v b := match a, b with
    | false, true => arrows.contains (u, v)
    | true, false => arrows.contains (v, u)
    | _, _ => false
  symmetric u a v b := by cases a <;> cases b <;> rfl
  loop_free u a b := by cases a <;> cases b <;> first | rfl | exact noLoop u
  no_arrow_of_undirected := by
    intro u v w mark h
    simp at h

/-- The empty vertex set. -/
def noVertex (_ : Fin n) : Bool := false

/-- Membership in `D_pcp(X, Y)`. The witness `c` lies in `De(X) \ X` and in
`An(Y)`, both taken in `G_{\overline X}`, and `v` descends from `c` in `G`. -/
def InDpcp (G : MixedGraph n) (x y : Fin n → Bool) (v : Fin n) : Prop :=
  ∃ c a, x c = false ∧ x a = true ∧ (cutIncoming G x).AncestorOf (· == c) a ∧
    (cutIncoming G x).AncestorOf y c ∧ G.AncestorOf (· == v) c

def dpcp (G : MixedGraph n) (x y : Fin n → Bool) (v : Fin n) : Bool :=
  (List.finRange n).any fun c =>
    !x c && ((List.finRange n).any fun a =>
      x a && ((cutIncoming G x).ancestorVertices (· == c)).contains a) &&
    ((cutIncoming G x).ancestorVertices y).contains c &&
    (G.ancestorVertices (· == v)).contains c

theorem dpcp_iff (G : MixedGraph n) (x y : Fin n → Bool) (v : Fin n) :
    dpcp G x y v = true ↔ InDpcp G x y v := by
  simp only [dpcp, InDpcp, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    Bool.not_eq_true', List.contains_iff_mem, MixedGraph.mem_ancestorVertices_iff]
  constructor
  · rintro ⟨c, ⟨⟨outside, a, inX, reach⟩, toY⟩, desc⟩
    exact ⟨c, a, outside, inX, reach, toY, desc⟩
  · rintro ⟨c, a, outside, inX, reach, toY, desc⟩
    exact ⟨c, ⟨⟨outside, a, inX, reach⟩, toY⟩, desc⟩

namespace MGraph

variable (m : MGraph n)

def indicator (v : Fin n) : Bool := m.role v == .indicator

def partiallyObserved (v : Fin n) : Bool := m.role v == .partiallyObserved

/-- `R_S` for the partially observed members of `S`. -/
def responses (s : Fin n → Bool) (r : Fin n) : Bool :=
  (List.finRange n).any fun w => s w && m.partiallyObserved w && m.response w == r

theorem responses_iff (s : Fin n → Bool) (r : Fin n) :
    m.responses s r = true ↔ ∃ w, s w = true ∧ m.role w = .partiallyObserved ∧ m.response w = r := by
  simp [responses, partiallyObserved, and_assoc]

theorem responses_role {s : Fin n → Bool} {r : Fin n} (h : m.responses s r = true) :
    m.role r = .indicator := by
  obtain ⟨w, _, isPartial, rfl⟩ := (m.responses_iff s r).mp h
  exact m.response_indicator w isPartial

/-- `R_W` for `W = V_m ∩ (X ∪ Y ∪ Z)`. -/
def responseSet (x y z : Fin n → Bool) : Fin n → Bool :=
  m.responses fun v => x v || y v || z v

/-- Disjoint sets `X`, `Y` and `Z` of substantive variables. -/
def RolesOk (x y z : Fin n → Bool) : Prop :=
  ∀ v, (x v = true → m.role v ≠ .indicator) ∧ (y v = true → m.role v ≠ .indicator) ∧
    (z v = true → m.role v ≠ .indicator) ∧ (x v = true → y v = false) ∧
    (x v = true → z v = false) ∧ (y v = true → z v = false)

def rolesOk (x y z : Fin n → Bool) : Bool :=
  (List.finRange n).all fun v =>
    (!x v || !m.indicator v) && (!y v || !m.indicator v) && (!z v || !m.indicator v) &&
      !(x v && y v) && !(x v && z v) && !(y v && z v)

theorem rolesOk_iff (x y z : Fin n → Bool) : m.rolesOk x y z = true ↔ m.RolesOk x y z := by
  simp only [rolesOk, RolesOk, List.all_eq_true, List.mem_finRange, true_implies]
  refine forall_congr' fun v => ?_
  cases x v <;> cases y v <;> cases z v <;> cases h : m.role v <;> simp [indicator, h]

end MGraph

/-- Definition 8. -/
structure Criterion (m : MGraph n) (x y z : Fin n → Bool) : Prop where
  roles : m.RolesOk x y z
  avoids_dpcp : ∀ v, z v = true → ¬ InDpcp m.graph x y v
  backdoor_separated :
    ¬ (properBackdoor m.graph x y).PathConnected y x (fun v => z v || m.responseSet x y z v)
  response_separated : ¬ (cutIncoming m.graph x).PathConnected y (m.responseSet x y z) x
  treatment_separated :
    ¬ (cutOutgoing m.graph x).PathConnected
      (fun v => x v && (m.graph.ancestorVertices (m.responseSet x y z)).contains v) y (fun _ => false)

def criterion (m : MGraph n) (x y z : Fin n → Bool) : Bool :=
  m.rolesOk x y z &&
    (List.finRange n).all (fun v => !z v || !dpcp m.graph x y v) &&
    (properBackdoor m.graph x y).mSeparated y x (fun v => z v || m.responseSet x y z v) &&
    (cutIncoming m.graph x).mSeparated y (m.responseSet x y z) x &&
    (cutOutgoing m.graph x).mSeparated
      (fun v => x v && (m.graph.ancestorVertices (m.responseSet x y z)).contains v) y (fun _ => false)

private theorem not_indicator_of_response {m : MGraph n} {x y z : Fin n → Bool} {v : Fin n}
    (inside : m.responseSet x y z v = true) (notIndicator : m.role v ≠ .indicator) : False :=
  notIndicator (m.responses_role inside)

theorem criterion_iff (m : MGraph n) (x y z : Fin n → Bool) :
    criterion m x y z = true ↔ Criterion m x y z := by
  have avoid : (List.finRange n).all (fun v => !z v || !dpcp m.graph x y v) = true ↔
      ∀ v, z v = true → ¬ InDpcp m.graph x y v := by
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      Bool.not_eq_true']
    refine forall_congr' fun v => ?_
    rw [← dpcp_iff]
    cases z v <;> cases dpcp m.graph x y v <;> simp
  constructor
  · intro h
    simp only [criterion, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨roles, avoids⟩, backdoor⟩, response⟩, treatment⟩ := h
    have roles := (m.rolesOk_iff x y z).mp roles
    refine ⟨roles, avoid.mp avoids, ?_, ?_, ?_⟩
    · refine ((properBackdoor m.graph x y).m_separated_iff_no_path _ _ _ ?_ ?_).mp backdoor
      · intro v hy
        have hz : z v = false := by
          cases hz : z v
          · rfl
          · exact absurd hz (by simp [(roles v).2.2.2.2.2 hy])
        cases hr : m.responseSet x y z v
        · simp [hz]
        · exact (not_indicator_of_response hr ((roles v).2.1 hy)).elim
      · intro v hy
        cases hx : x v
        · rfl
        · simp [(roles v).2.2.2.1 hx] at hy
    · refine ((cutIncoming m.graph x).m_separated_iff_no_path _ _ _ ?_ ?_).mp response
      · intro v hy
        cases hx : x v
        · rfl
        · simp [(roles v).2.2.2.1 hx] at hy
      · intro v hy
        cases hr : m.responseSet x y z v
        · rfl
        · exact (not_indicator_of_response hr ((roles v).2.1 hy)).elim
    · refine ((cutOutgoing m.graph x).m_separated_iff_no_path _ _ _ (fun _ _ => rfl) ?_).mp treatment
      intro v hx
      exact (roles v).2.2.2.1 (Bool.and_eq_true_iff.mp hx).1
  · rintro ⟨roles, avoids, backdoor, response, treatment⟩
    simp only [criterion, Bool.and_eq_true]
    refine ⟨⟨⟨⟨(m.rolesOk_iff x y z).mpr roles, avoid.mpr avoids⟩, ?_⟩, ?_⟩, ?_⟩
    · refine ((properBackdoor m.graph x y).m_separated_iff_no_path _ _ _ ?_ ?_).mpr backdoor
      · intro v hy
        have hz : z v = false := by
          cases hz : z v
          · rfl
          · exact absurd hz (by simp [(roles v).2.2.2.2.2 hy])
        cases hr : m.responseSet x y z v
        · simp [hz]
        · exact (not_indicator_of_response hr ((roles v).2.1 hy)).elim
      · intro v hy
        cases hx : x v
        · rfl
        · simp [(roles v).2.2.2.1 hx] at hy
    · refine ((cutIncoming m.graph x).m_separated_iff_no_path _ _ _ ?_ ?_).mpr response
      · intro v hy
        cases hx : x v
        · rfl
        · simp [(roles v).2.2.2.1 hx] at hy
      · intro v hy
        cases hr : m.responseSet x y z v
        · rfl
        · exact (not_indicator_of_response hr ((roles v).2.1 hy)).elim
    · refine ((cutOutgoing m.graph x).m_separated_iff_no_path _ _ _ (fun _ _ => rfl) ?_).mpr treatment
      intro v hx
      exact (roles v).2.2.2.1 (Bool.and_eq_true_iff.mp hx).1

end

end OpenCausalScience.Papers.SaadatiTian2019.Criterion
