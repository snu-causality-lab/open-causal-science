module
public import OpenCausalScience.Papers.SaadatiTian2019.Criterion

/-! # Runs of ListMAdj that cannot reach an output

Saadati and Tian (ECML PKDD 2019, camera-ready),
[Algorithm 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=11)
and [Theorem 2](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=12).
`ListSepConditions` outputs `I \ R` only when `I = E` (line 7). Line 10
chooses the next variable from `E \ (I ∪ R)`, so indicators never leave `E`
on their own. Lines 14–16 move a partially observed `W` only together with
its indicator, and only when `R_W ∈ E`.

`Outputs` collects the outputs of every run. The test at line 6, which
combines two separation tests with the `FindSep` oracle, is an arbitrary
Boolean function of `I` and `E`, and line 10 may pick any eligible
variable. Two configurations block every output: an indicator in `E \ I`
whose variable has left `E`, or a partially observed variable in `E \ I`
whose indicator has left `E`. Line 3 creates one of them whenever
`D_pcp(X, Y)` contains exactly one of `V` and `R_V` for a partially
observed `V` outside `X ∪ Y`.
-/

namespace OpenCausalScience.Papers.SaadatiTian2019.ListMAdj

open OpenCausalScience Criterion

@[expose] public section

variable {n : Nat}

def insertVertex (s : Fin n → Bool) (w : Fin n) : Fin n → Bool := fun v => s v || v == w

def eraseVertex (s : Fin n → Bool) (w : Fin n) : Fin n → Bool := fun v => s v && !(v == w)

/-- Outputs of `ListSepConditions(G, X, Y, R, V_o, V_m, I, E)` over all runs.
`test I E` stands for the condition at line 6. -/
inductive Outputs (m : MGraph n) (test : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool) → Prop
  | output {I E} : test I E = true → I = E →
      Outputs m test I E (fun v => I v && !m.indicator v)
  | includeObserved {I E Z} (w : Fin n) : test I E = true → I ≠ E → E w = true → I w = false →
      m.role w = .observed → Outputs m test (insertVertex I w) E Z → Outputs m test I E Z
  | excludeObserved {I E Z} (w : Fin n) : test I E = true → I ≠ E → E w = true → I w = false →
      m.role w = .observed → Outputs m test I (eraseVertex E w) Z → Outputs m test I E Z
  | includeMissing {I E Z} (w : Fin n) : test I E = true → I ≠ E → E w = true → I w = false →
      m.role w = .partiallyObserved → E (m.response w) = true →
      Outputs m test (insertVertex (insertVertex I w) (m.response w)) E Z → Outputs m test I E Z
  | excludeMissing {I E Z} (w : Fin n) : test I E = true → I ≠ E → E w = true → I w = false →
      m.role w = .partiallyObserved → E (m.response w) = true →
      Outputs m test I (eraseVertex (eraseVertex E w) (m.response w)) Z → Outputs m test I E Z

/-- A vertex of `E \ I` that no step of `ListSepConditions` can move. -/
def Stuck (m : MGraph n) (I E : Fin n → Bool) : Prop :=
  ∃ v, E v = true ∧ I v = false ∧
    ((m.role v = .indicator ∧ ∀ w, m.role w = .partiallyObserved → m.response w = v → E w = false) ∨
      (m.role v = .partiallyObserved ∧ E (m.response v) = false))

private theorem insert_false {s : Fin n → Bool} {v w : Fin n} (hv : s v = false) (ne : v ≠ w) :
    insertVertex s w v = false := by
  simp [insertVertex, hv, ne]

private theorem erase_true {s : Fin n → Bool} {v w : Fin n} (hv : s v = true) (ne : v ≠ w) :
    eraseVertex s w v = true := by
  simp [eraseVertex, hv, ne]

private theorem erase_false {s : Fin n → Bool} {v : Fin n} (w : Fin n) (hv : s v = false) :
    eraseVertex s w v = false := by
  simp [eraseVertex, hv]

private theorem erase_le {s : Fin n → Bool} {v : Fin n} (w : Fin n) (hv : eraseVertex s w v = true) :
    s v = true := (Bool.and_eq_true_iff.mp hv).1

private theorem ne_of_role (m : MGraph n) {v w : Fin n} (h : m.role v ≠ m.role w) : v ≠ w := by
  rintro rfl
  exact h rfl

/-- A moved pair `w, R_w` misses the stuck vertex. -/
private theorem stuck_avoids_pair {m : MGraph n} {E : Fin n → Bool} {v w : Fin n}
    (wPartial : m.role w = .partiallyObserved) (wIn : E w = true) (rIn : E (m.response w) = true)
    (stuck : (m.role v = .indicator ∧ ∀ u, m.role u = .partiallyObserved → m.response u = v → E u = false) ∨
      (m.role v = .partiallyObserved ∧ E (m.response v) = false)) :
    v ≠ w ∧ v ≠ m.response w := by
  rcases stuck with ⟨vIndicator, orphan⟩ | ⟨vPartial, rOut⟩
  · refine ⟨ne_of_role m (by simp [vIndicator, wPartial]), ?_⟩
    rintro rfl
    simp [orphan w wPartial rfl] at wIn
  · refine ⟨?_, ne_of_role m (by simp [vPartial, m.response_indicator w wPartial])⟩
    rintro rfl
    simp [rOut] at rIn

/-- No run started from a stuck configuration outputs anything. -/
theorem no_output_of_stuck {m : MGraph n} {test : (Fin n → Bool) → (Fin n → Bool) → Bool}
    {I E Z : Fin n → Bool} (run : Outputs m test I E Z) : ¬ Stuck m I E := by
  induction run with
  | output _ same =>
    rintro ⟨v, inE, notI, _⟩
    rw [same] at notI
    simp [inE] at notI
  | includeObserved w _ _ _ _ wObserved _ ih =>
    rintro ⟨v, inE, notI, kind⟩
    have ne : v ≠ w := by
      rcases kind with ⟨h, _⟩ | ⟨h, _⟩ <;> exact ne_of_role m (by simp [h, wObserved])
    exact ih ⟨v, inE, insert_false notI ne, kind⟩
  | excludeObserved w _ _ _ _ wObserved _ ih =>
    rintro ⟨v, inE, notI, kind⟩
    have ne : v ≠ w := by
      rcases kind with ⟨h, _⟩ | ⟨h, _⟩ <;> exact ne_of_role m (by simp [h, wObserved])
    refine ih ⟨v, erase_true inE ne, notI, ?_⟩
    rcases kind with ⟨h, orphan⟩ | ⟨h, out⟩
    · exact .inl ⟨h, fun u hu same => erase_false w (orphan u hu same)⟩
    · exact .inr ⟨h, erase_false w out⟩
  | includeMissing w _ _ wIn _ wPartial rIn _ ih =>
    rintro ⟨v, inE, notI, kind⟩
    obtain ⟨ne, neR⟩ := stuck_avoids_pair wPartial wIn rIn kind
    exact ih ⟨v, inE, insert_false (insert_false notI ne) neR, kind⟩
  | excludeMissing w _ _ wIn _ wPartial rIn _ ih =>
    rintro ⟨v, inE, notI, kind⟩
    obtain ⟨ne, neR⟩ := stuck_avoids_pair wPartial wIn rIn kind
    refine ih ⟨v, erase_true (erase_true inE ne) neR, notI, ?_⟩
    rcases kind with ⟨h, orphan⟩ | ⟨h, out⟩
    · exact .inl ⟨h, fun u hu same =>
        erase_false (m.response w) (erase_false w (orphan u hu same))⟩
    · exact .inr ⟨h, erase_false (m.response w) (erase_false w out)⟩

/-- Line 4: `I = R_{X ∩ V_m} ∪ R_{Y ∩ V_m}`. -/
def initialIncluded (m : MGraph n) (x y : Fin n → Bool) : Fin n → Bool :=
  m.responses fun v => x v || y v

/-- Line 3: `E = (V_o ∪ V_m ∪ R) \ (X ∪ Y ∪ D_pcp(X, Y))`. -/
def initialCandidates (m : MGraph n) (x y : Fin n → Bool) : Fin n → Bool :=
  fun v => !x v && !y v && !dpcp m.graph x y v

/-- The outputs of `ListMAdj(G, X, Y, V_o, V_m, R)` over all runs. -/
def ListMAdjOutputs (m : MGraph n) (test : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (x y Z : Fin n → Bool) : Prop :=
  Outputs m test (initialIncluded m x y) (initialCandidates m x y) Z

/-- If `D_pcp(X, Y)` separates a partially observed `V ∉ X ∪ Y` from its
indicator, no run of `ListMAdj` outputs any set. -/
theorem no_output_of_split_pair (m : MGraph n) (test : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (x y : Fin n → Bool) (substantive : ∀ v, x v = true ∨ y v = true → m.role v ≠ .indicator)
    (v : Fin n) (vPartial : m.role v = .partiallyObserved) (vx : x v = false) (vy : y v = false)
    (split : dpcp m.graph x y v ≠ dpcp m.graph x y (m.response v)) (Z : Fin n → Bool) :
    ¬ ListMAdjOutputs m test x y Z := by
  intro run
  apply no_output_of_stuck run
  have rIndicator := m.response_indicator v vPartial
  have rx : x (m.response v) = false := by
    cases h : x (m.response v)
    · rfl
    · exact absurd rIndicator (substantive _ (.inl h))
  have ry : y (m.response v) = false := by
    cases h : y (m.response v)
    · rfl
    · exact absurd rIndicator (substantive _ (.inr h))
  cases hv : dpcp m.graph x y v <;> cases hr : dpcp m.graph x y (m.response v) <;>
    rw [hv, hr] at split
  · exact absurd rfl split
  · refine ⟨v, by simp [initialCandidates, vx, vy, hv], ?_, .inr ⟨vPartial, ?_⟩⟩
    · cases h : initialIncluded m x y v
      · rfl
      · have := m.responses_role h
        simp [vPartial] at this
    · simp [initialCandidates, hr]
  · refine ⟨m.response v, by simp [initialCandidates, rx, ry, hr], ?_, .inl ⟨rIndicator, ?_⟩⟩
    · cases h : initialIncluded m x y (m.response v)
      · rfl
      · obtain ⟨w, inXY, wPartial, same⟩ := (m.responses_iff _ _).mp h
        have := m.response_injective w v wPartial vPartial same
        subst this
        simp [vx, vy] at inXY
    · intro w wPartial same
      have := m.response_injective w v wPartial vPartial same
      subst this
      simp [initialCandidates, hv]
  · exact absurd rfl split

end

end OpenCausalScience.Papers.SaadatiTian2019.ListMAdj
