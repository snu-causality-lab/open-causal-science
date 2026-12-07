module
public import OpenCausalScience.Papers.SaadatiTian2019.Criterion

/-! # The published m-graphs under Definition 8

Saadati and Tian (ECML PKDD 2019, camera-ready),
[Figure 1](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=2),
[Figure 3](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=8)
and [Figure 4](https://faculty.sites.iastate.edu/jtian/files/inline-files/ecml-19-cmr.pdf#page=9).
Candidate sets range over the substantive variables outside `X ∪ Y`.

* Figure 1(b): `∅` is an m-adjustment set, giving `P(y | do(x)) = P(y | x, R_X = 1)`.
* Figure 1(c): no candidate satisfies Definition 8.
* Figure 3: exactly `{V_m1}` and `{V_m1, V_m2}` satisfy Definition 8, and
  `{V_m1, V_m2}` violates condition (c) of Proposition 1.
* Figure 4 with `k = 1`: a candidate satisfies Definition 8 exactly when it
  meets `{V_11, V_12, V_13}` and avoids `V_2`. That gives 28 sets, including
  the 7 sets counted in the text.
-/

namespace OpenCausalScience.Papers.SaadatiTian2019.Figures

open OpenCausalScience Criterion

@[expose] public section

/-! ## Figure 1(b) -/

namespace Figure1b

abbrev x : Fin 3 := 0
abbrev y : Fin 3 := 1
abbrev rx : Fin 3 := 2

def role (v : Fin 3) : Role :=
  if v = x then .partiallyObserved else if v = rx then .indicator else .observed

def mgraph : MGraph 3 where
  graph := directedGraph [(x, y), (x, rx)] (by decide)
  role := role
  response _ := rx
  response_indicator := by decide
  response_injective := by decide
  indicator_not_parent := by decide

theorem empty_satisfies : Criterion mgraph (· == x) (· == y) noVertex :=
  (criterion_iff _ _ _ _).mp (by cbv)

end Figure1b

/-! ## Figure 1(c) -/

namespace Figure1c

abbrev z : Fin 4 := 0
abbrev x : Fin 4 := 1
abbrev y : Fin 4 := 2
abbrev rx : Fin 4 := 3

def role (v : Fin 4) : Role :=
  if v = x then .partiallyObserved else if v = rx then .indicator else .observed

def mgraph : MGraph 4 where
  graph := directedGraph [(z, x), (z, y), (x, y), (x, rx), (y, rx)] (by decide)
  role := role
  response _ := rx
  response_indicator := by decide
  response_injective := by decide
  indicator_not_parent := by decide

theorem no_candidate : ∀ a : Bool, criterion mgraph (· == x) (· == y) (fun v => a && v == z) = false := by
  apply of_decide_eq_true
  cbv

end Figure1c

/-! ## Figure 3 -/

namespace Figure3

abbrev vm1 : Fin 6 := 0
abbrev vm2 : Fin 6 := 1
abbrev r1 : Fin 6 := 2
abbrev r2 : Fin 6 := 3
abbrev x : Fin 6 := 4
abbrev y : Fin 6 := 5

def role (v : Fin 6) : Role :=
  if v = vm1 ∨ v = vm2 then .partiallyObserved
  else if v = r1 ∨ v = r2 then .indicator else .observed

def mgraph : MGraph 6 where
  graph := directedGraph [(vm2, r1), (vm2, r2), (vm2, x), (vm1, x), (vm1, y), (x, y)] (by decide)
  role := role
  response v := if v = vm2 then r2 else r1
  response_indicator := by decide
  response_injective := by decide
  indicator_not_parent := by decide

def candidate (a b : Bool) (v : Fin 6) : Bool := (a && v == vm1) || (b && v == vm2)

theorem valid_iff_contains_vm1 :
    ∀ a b : Bool, criterion mgraph (· == x) (· == y) (candidate a b) = a := by
  apply of_decide_eq_true
  cbv

theorem vm1_satisfies : Criterion mgraph (· == x) (· == y) (candidate true false) :=
  (criterion_iff _ _ _ _).mp (valid_iff_contains_vm1 true false)

theorem both_satisfy : Criterion mgraph (· == x) (· == y) (candidate true true) :=
  (criterion_iff _ _ _ _).mp (valid_iff_contains_vm1 true true)

/-- Condition (c) of Proposition 1 fails for `{V_m1, V_m2}`: the set is
d-connected to `R_W = {R_1, R_2}` given the empty set. -/
theorem both_violate_proposition1_c :
    mgraph.graph.PathConnected (candidate true true)
      (mgraph.responseSet (· == x) (· == y) (candidate true true)) noVertex := by
  have computed : mgraph.graph.mSeparated (candidate true true)
      (mgraph.responseSet (· == x) (· == y) (candidate true true)) noVertex = false := by
    cbv
  have iff := mgraph.graph.m_separated_iff_no_path (candidate true true)
    (mgraph.responseSet (· == x) (· == y) (candidate true true)) noVertex
    (fun _ _ => rfl) (by decide)
  rw [computed] at iff
  exact Classical.byContradiction fun h => Bool.noConfusion (iff.mpr h)

end Figure3

/-! ## Figure 4 with one row -/

namespace Figure4

abbrev x : Fin 10 := 0
abbrev y : Fin 10 := 1
abbrev v11 : Fin 10 := 2
abbrev v12 : Fin 10 := 3
abbrev v13 : Fin 10 := 4
abbrev v1 : Fin 10 := 5
abbrev v2 : Fin 10 := 6
abbrev v3 : Fin 10 := 7
abbrev r11 : Fin 10 := 8
abbrev r13 : Fin 10 := 9

def role (v : Fin 10) : Role :=
  if v = v11 ∨ v = v13 then .partiallyObserved
  else if v = r11 ∨ v = r13 then .indicator else .observed

def mgraph : MGraph 10 where
  graph := directedGraph
    [(v11, x), (v11, v12), (v12, v13), (v13, y), (x, y), (v1, x), (v1, r11), (y, v2), (v3, v2),
      (v3, r13)] (by decide)
  role := role
  response v := if v = v13 then r13 else r11
  response_indicator := by decide
  response_injective := by decide
  indicator_not_parent := by decide

/-- A candidate set among `V_11, V_12, V_13, V_1, V_3, V_2`. -/
def candidate (a b c d e f : Bool) (v : Fin 10) : Bool :=
  (a && v == v11) || (b && v == v12) || (c && v == v13) || (d && v == v1) || (e && v == v3) ||
    (f && v == v2)

set_option maxHeartbeats 4000000 in
theorem valid_iff :
    ∀ a b c d e f : Bool, criterion mgraph (· == x) (· == y) (candidate a b c d e f) =
      ((a || b || c) && !f) := by
  intro a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> cbv

def bools : List Bool := [false, true]

def allCandidates : List (Bool × Bool × Bool × Bool × Bool × Bool) :=
  bools.flatMap fun a => bools.flatMap fun b => bools.flatMap fun c =>
    bools.flatMap fun d => bools.flatMap fun e => bools.map fun f => (a, b, c, d, e, f)

theorem valid_count :
    (allCandidates.filter fun p =>
      criterion mgraph (· == x) (· == y)
        (candidate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)).length = 28 := by
  have characterized : (fun p : Bool × Bool × Bool × Bool × Bool × Bool =>
      criterion mgraph (· == x) (· == y)
        (candidate p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)) =
      fun p => (p.1 || p.2.1 || p.2.2.1) && !p.2.2.2.2.2 := by
    funext p
    exact valid_iff _ _ _ _ _ _
  rw [characterized]
  decide

end Figure4

end

end OpenCausalScience.Papers.SaadatiTian2019.Figures
