import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Tools

set_option linter.unusedSectionVars false

/-!
# Proposition 2 (`prop: merging`): merging the PAST equalities

Source: `sections/03.Counterfactual_Identification.tex` (tool ⑤, Algorithm `alg: merging`) and
`sections/Appendix_Proofs.tex` (proof of Proposition 2), manuscript `40459ca`.

The PAST representation (`Past`) is a list of equalities `W_{i[p_i]} = w_i`, `i < m`: the
variable `var i`, the response symbol `w_i` (a specified value for a queried response, the
response's own summation index otherwise, `Past.resp`) and, for every possible parent `t`, the
symbol `par i t` that supplies its intervention value.  A symbol is a specified value or a
summation index (`Sym`).  An assignment `σ` gives every response a value (`Past.Assignment`);
it is admissible when queried responses take their specified values.  At an exogenous value
`u`, equality `i` holds when the potential response of `var i` under the intervention on its
possible parents (`dom`) with the values supplied by `par i` is `σ i` (`Past.Holds`).

`merge` refines a partition of the equalities (`Past.refine`, from `Past.initial`: equal
variables) until it is stable; two symbols are identified when they are linked by responses of
one block (`Past.Same`, the symbol groups `𝔾_Π`).

* `refine_stationary`, `limit_stable`, `stable_le_iterate`: refinement becomes stationary
  within `m * m` rounds, its limit is stable and every stable partition refines it (the
  coarsest stable partition).
* `block_eq`, `same_ev`: in every compatible SCM, at every exogenous value satisfying all
  equalities, responses of one block of a stable partition have equal values, so every final
  symbol group has a single value (induction along the causal order, using only the actual
  parents, `Mech.pa ⊆ dom`).
* `conflict_zero`: a group with two distinct specified values makes the conjunction
  impossible (`merge` returns 0).
* `holds_of_representatives`: conversely, an assignment constant on the groups that satisfies
  the equality of one member per block satisfies all equalities.
* `merging` (**Proposition 2**): for a stable partition, with one retained equality per block,
  the original ancestral sum equals the sum, over the assignments constant on the final
  groups, of the probability of the retained equalities.  The admissible assignments constant
  on the groups are the assignments of one value per group without a specified value (the
  summation indices `𝐛`), so this is `P(y⋆) = ∑_𝐛 P(T⋆ = t)`.
-/

open Finset

namespace Mec.CtfMec.Merge

variable {n m : ℕ} {X : Fin n → Type}

/-- A symbol: a specified value of a variable, or the summation index of a response. -/
inductive Sym (X : Fin n → Type) (m : ℕ) where
  | spec : (Σ t, X t) → Sym X m
  | idx : Fin m → Sym X m

/-- The PAST representation `{W_{i[p_i]} = w_i}_{i<m}`. -/
structure Past (X : Fin n → Type) (m : ℕ) where
  var : Fin m → Fin n
  value : (i : Fin m) → Option (X (var i))
  par : Fin m → Fin n → Sym X m

/-- Read a value of `t` from a value of some variable (the default if the variable differs). -/
def extract [∀ t, Inhabited (X t)] (t : Fin n) (p : Σ t, X t) : X t :=
  if h : p.1 = t then h ▸ p.2 else default

theorem extract_mk [∀ t, Inhabited (X t)] (t : Fin n) (x : X t) : extract t ⟨t, x⟩ = x := by
  simp [extract]

namespace Past

variable (R : Past X m)

/-- The response symbol `w_i`. -/
def resp (i : Fin m) : Sym X m :=
  match R.value i with
  | some y => .spec ⟨R.var i, y⟩
  | none => .idx i

/-- The variable a symbol is a value of. -/
def owner : Sym X m → Fin n
  | .spec p => p.1
  | .idx j => R.var j

/-- Every parent symbol is a value of that parent. -/
def WellFormed : Prop := ∀ i t, R.owner (R.par i t) = t

/-- Values of all responses. -/
abbrev Assignment := (j : Fin m) → X (R.var j)

/-- Queried responses take their specified values. -/
def Admissible (σ : R.Assignment) : Prop := ∀ j y, R.value j = some y → σ j = y

/-- The value of a symbol. -/
def ev (σ : R.Assignment) : Sym X m → Σ t, X t
  | .spec p => p
  | .idx j => ⟨R.var j, σ j⟩

theorem owner_resp (i : Fin m) : R.owner (R.resp i) = R.var i := by
  unfold resp
  cases R.value i <;> rfl

theorem ev_resp {σ : R.Assignment} (adm : R.Admissible σ) (i : Fin m) :
    R.ev σ (R.resp i) = ⟨R.var i, σ i⟩ := by
  unfold resp
  cases hv : R.value i with
  | none => rfl
  | some y =>
    simp only [ev]
    rw [adm i y hv]

theorem ev_fst (σ : R.Assignment) (a : Sym X m) : (R.ev σ a).1 = R.owner a := by
  cases a <;> rfl

variable [∀ t, Inhabited (X t)]

/-- The intervention values supplied to equality `i`. -/
def parents (σ : R.Assignment) (i : Fin m) : ∀ t, X t :=
  fun t => extract t (R.ev σ (R.par i t))

variable {L : Type} {U : L → Type} [DecidableEq L]

/-- Equality `i` at the exogenous value `u`: `W_{i[p_i]}(u) = w_i`. -/
def Holds (M : Mech n X L U) (dom : Fin n → Finset (Fin n)) (σ : R.Assignment)
    (u : ∀ l, U l) (i : Fin m) : Prop :=
  M.resp (dom (R.var i)) (R.parents σ i) u (R.var i) = σ i

theorem holds_eq {M : Mech n X L U} {dom : Fin n → Finset (Fin n)} {σ : R.Assignment}
    {u : ∀ l, U l} {i : Fin m} (h : R.Holds M dom σ u i) :
    M.resp (dom (R.var i)) (R.parents σ i) u (R.var i) = σ i := h

/-! ## Partitions and symbol groups -/

/-- One generating identification: the responses of two equalities in one block. -/
def Gen (B : Fin m → Fin m → Prop) (a b : Sym X m) : Prop :=
  ∃ i j, B i j ∧ ((a = R.resp i ∧ b = R.resp j) ∨ (a = R.resp j ∧ b = R.resp i))

/-- Two symbols in one group of `B`. -/
def Same (B : Fin m → Fin m → Prop) : Sym X m → Sym X m → Prop :=
  Relation.ReflTransGen (R.Gen B)

/-- Blocks contain equalities of one variable. -/
def Respects (B : Fin m → Fin m → Prop) : Prop := ∀ i j, B i j → R.var i = R.var j

/-- After substitution, equalities of one block have the same intervention assignment. -/
def Stable (dom : Fin n → Finset (Fin n)) (B : Fin m → Fin m → Prop) : Prop :=
  ∀ i j, B i j → ∀ t ∈ dom (R.var i), R.Same B (R.par i t) (R.par j t)

/-- A group with two distinct specified values (`merge` returns 0). -/
def Conflict (B : Fin m → Fin m → Prop) : Prop :=
  ∃ p q, p ≠ q ∧ R.Same B (.spec p) (.spec q)

/-- `Π⁰`: equalities of the same variable. -/
def initial : Fin m → Fin m → Prop := fun i j => R.var i = R.var j

/-- One refinement round (`eq: merging refinement`). -/
def refine (dom : Fin n → Finset (Fin n)) (B : Fin m → Fin m → Prop) : Fin m → Fin m → Prop :=
  fun i j => B i j ∧ ∀ t ∈ dom (R.var i), R.Same B (R.par i t) (R.par j t)

/-- `Π^k`. -/
def iterate (dom : Fin n → Finset (Fin n)) : ℕ → Fin m → Fin m → Prop
  | 0 => R.initial
  | k + 1 => R.refine dom (iterate dom k)

theorem same_mono {B B' : Fin m → Fin m → Prop} (le : ∀ i j, B i j → B' i j) {a b : Sym X m}
    (h : R.Same B a b) : R.Same B' a b := by
  induction h with
  | refl => exact .refl
  | tail _ step ih =>
    obtain ⟨i, j, hij, rest⟩ := step
    exact ih.tail ⟨i, j, le i j hij, rest⟩

theorem iterate_succ_le (dom : Fin n → Finset (Fin n)) (k : ℕ) (i j : Fin m)
    (h : R.iterate dom (k + 1) i j) : R.iterate dom k i j := h.1

theorem iterate_respects (dom : Fin n → Finset (Fin n)) :
    ∀ k, R.Respects (R.iterate dom k)
  | 0 => fun _ _ h => h
  | k + 1 => fun i j h => iterate_respects dom k i j h.1

/-- Every stable partition respecting the variables refines every `Π^k`. -/
theorem stable_le_iterate (dom : Fin n → Finset (Fin n)) {B : Fin m → Fin m → Prop}
    (hB : R.Respects B) (hS : R.Stable dom B) :
    ∀ k i j, B i j → R.iterate dom k i j
  | 0, i, j, h => hB i j h
  | k + 1, i, j, h =>
    ⟨stable_le_iterate dom hB hS k i j h, fun t ht =>
      R.same_mono (stable_le_iterate dom hB hS k) (hS i j h t ht)⟩

/-- A stationary round is stable. -/
theorem stable_of_stationary (dom : Fin n → Finset (Fin n)) {k : ℕ}
    (stationary : ∀ i j, R.iterate dom (k + 1) i j ↔ R.iterate dom k i j) :
    R.Stable dom (R.iterate dom k) :=
  fun i j h => ((stationary i j).mpr h).2

private noncomputable def count (B : Fin m → Fin m → Prop) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : Fin m × Fin m => B p.1 p.2).card

/-- Refinement becomes stationary within `m * m` rounds. -/
theorem refine_stationary (dom : Fin n → Finset (Fin n)) :
    ∃ k ≤ m * m, ∀ i j, R.iterate dom (k + 1) i j ↔ R.iterate dom k i j := by
  classical
  by_contra none
  have total (B : Fin m → Fin m → Prop) : count B ≤ m * m := by
    unfold count
    exact (Finset.card_filter_le _ _).trans (by simp)
  have drop (k : ℕ) (hk : k ≤ m * m) :
      count (R.iterate dom (k + 1)) < count (R.iterate dom k) := by
    have notAll : ¬ ∀ i j, (R.iterate dom (k + 1) i j ↔ R.iterate dom k i j) :=
      fun h => none ⟨k, hk, h⟩
    obtain ⟨i, notAllJ⟩ := not_forall.mp notAll
    obtain ⟨j, differ⟩ := not_forall.mp notAllJ
    have old : R.iterate dom k i j := by
      by_contra absent
      exact differ ⟨fun h => R.iterate_succ_le dom k i j h, fun h => (absent h).elim⟩
    have new : ¬ R.iterate dom (k + 1) i j := fun h =>
      differ ⟨fun _ => R.iterate_succ_le dom k i j h, fun _ => h⟩
    have sub : (Finset.univ.filter fun p : Fin m × Fin m => R.iterate dom (k + 1) p.1 p.2) ⊂
        Finset.univ.filter fun p : Fin m × Fin m => R.iterate dom k p.1 p.2 := by
      refine (Finset.ssubset_iff_of_subset (fun p hp => ?_)).mpr ⟨(i, j), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact R.iterate_succ_le dom k _ _ hp
      · simpa using old
      · simpa using new
    unfold count
    exact Finset.card_lt_card sub
  have bound (k : ℕ) (hk : k ≤ m * m + 1) : count (R.iterate dom k) + k ≤ m * m := by
    induction k with
    | zero =>
      have := total (R.iterate dom 0)
      omega
    | succ k ih =>
      have := drop k (by omega)
      have := ih (by omega)
      omega
  have := bound (m * m + 1) le_rfl
  omega

/-! ## Values of the final groups -/

theorem owner_of_same {B : Fin m → Fin m → Prop} (hB : R.Respects B) {a b : Sym X m}
    (h : R.Same B a b) : R.owner a = R.owner b := by
  induction h with
  | refl => rfl
  | tail _ step ih =>
    obtain ⟨i, j, hij, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := step
    · rw [ih, owner_resp, owner_resp, hB i j hij]
    · rw [ih, owner_resp, owner_resp, hB i j hij]

/-- Values propagate along a group once the blocks of its variable have equal values. -/
theorem ev_of_same {B : Fin m → Fin m → Prop} (hB : R.Respects B) (σ : R.Assignment)
    {t : Fin n} (blocks : ∀ i j, B i j → R.var i = t → R.ev σ (R.resp i) = R.ev σ (R.resp j))
    {a b : Sym X m} (h : R.Same B a b) (ha : R.owner a = t) : R.ev σ a = R.ev σ b := by
  induction h with
  | refl => rfl
  | @tail b c first step ih =>
    have hb : R.owner b = t := (R.owner_of_same hB first).symm.trans ha
    obtain ⟨i, j, hij, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := step
    · rw [owner_resp] at hb
      exact ih.trans (blocks i j hij hb)
    · rw [owner_resp, ← hB i j hij] at hb
      exact ih.trans (blocks i j hij hb).symm

theorem sigma_resp_congr' (M : Mech n X L U) {dom : Fin n → Finset (Fin n)} {v w : Fin n}
    (h : v = w) {x x' : ∀ t, X t} (hx : ∀ t ∈ dom v, x t = x' t) (u : ∀ l, U l) :
    (⟨v, M.resp (dom v) x u v⟩ : Σ t, X t) = ⟨w, M.resp (dom w) x' u w⟩ := by
  subst h
  rw [Mech.resp_congr u hx]

theorem sigma_resp_congr (M : Mech n X L U) {dom : Fin n → Finset (Fin n)}
    (hpa : ∀ v, M.pa v ⊆ dom v) (hself : ∀ v, v ∉ dom v) {v w : Fin n} (h : v = w)
    {x x' : ∀ t, X t} (hx : ∀ t ∈ M.pa v, x t = x' t) (u : ∀ l, U l) :
    (⟨v, M.resp (dom v) x u v⟩ : Σ t, X t) = ⟨w, M.resp (dom w) x' u w⟩ := by
  subst h
  rw [Mech.resp_of_pa_subset (hself v) (hpa v), Mech.resp_of_pa_subset (hself v) (hpa v),
    M.f_pa v x x' u hx]

/-- In a compatible SCM, at an exogenous value where all equalities hold, the responses of
one block of a stable partition have equal values. -/
theorem block_eq (M : Mech n X L U) {dom : Fin n → Finset (Fin n)}
    (hpa : ∀ v, M.pa v ⊆ dom v) (hself : ∀ v, v ∉ dom v) (hW : R.WellFormed)
    {B : Fin m → Fin m → Prop} (hB : R.Respects B) (hS : R.Stable dom B)
    {σ : R.Assignment} (adm : R.Admissible σ) {u : ∀ l, U l}
    (holds : ∀ i, R.Holds M dom σ u i) :
    ∀ i j, B i j → R.ev σ (R.resp i) = R.ev σ (R.resp j) := by
  suffices key : ∀ r, ∀ i j, M.rank (R.var i) = r → B i j →
      R.ev σ (R.resp i) = R.ev σ (R.resp j) from fun i j h => key _ i j rfl h
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i j hr hij
    rw [R.ev_resp adm i, R.ev_resp adm j, ← R.holds_eq (holds i), ← R.holds_eq (holds j)]
    apply sigma_resp_congr M hpa hself (hB i j hij)
    intro t ht
    have lower : M.rank t < r := hr ▸ M.pa_rank ht
    have blocks : ∀ k l, B k l → R.var k = t → R.ev σ (R.resp k) = R.ev σ (R.resp l) :=
      fun k l hkl hk => ih (M.rank t) lower k l (by rw [hk]) hkl
    have equal := R.ev_of_same hB σ blocks (hS i j hij t (hpa _ ht)) (hW i t)
    unfold parents
    rw [equal]

/-- Every final symbol group has a single value. -/
theorem same_ev (M : Mech n X L U) {dom : Fin n → Finset (Fin n)}
    (hpa : ∀ v, M.pa v ⊆ dom v) (hself : ∀ v, v ∉ dom v) (hW : R.WellFormed)
    {B : Fin m → Fin m → Prop} (hB : R.Respects B) (hS : R.Stable dom B)
    {σ : R.Assignment} (adm : R.Admissible σ) {u : ∀ l, U l}
    (holds : ∀ i, R.Holds M dom σ u i) {a b : Sym X m} (h : R.Same B a b) :
    R.ev σ a = R.ev σ b :=
  R.ev_of_same hB σ (fun i j hij _ => R.block_eq M hpa hself hW hB hS adm holds i j hij) h rfl

/-- A group with two distinct specified values makes the conjunction impossible. -/
theorem conflict_zero (M : Mech n X L U) {dom : Fin n → Finset (Fin n)}
    (hpa : ∀ v, M.pa v ⊆ dom v) (hself : ∀ v, v ∉ dom v) (hW : R.WellFormed)
    {B : Fin m → Fin m → Prop} (hB : R.Respects B) (hS : R.Stable dom B) (conflict : R.Conflict B)
    {σ : R.Assignment} (adm : R.Admissible σ) (u : ∀ l, U l) : ¬ ∀ i, R.Holds M dom σ u i := by
  intro holds
  obtain ⟨p, q, differ, same⟩ := conflict
  exact differ (R.same_ev M hpa hself hW hB hS adm holds same)

/-- An assignment constant on the groups that satisfies the equality of one member of each
block satisfies every equality. -/
theorem holds_of_representatives (M : Mech n X L U) {dom : Fin n → Finset (Fin n)}
    {B : Fin m → Fin m → Prop} (hB : R.Respects B) (hS : R.Stable dom B)
    {σ : R.Assignment} (adm : R.Admissible σ)
    (constant : ∀ a b, R.Same B a b → R.ev σ a = R.ev σ b) {u : ∀ l, U l}
    (I : Finset (Fin m)) (cover : ∀ j, ∃ i ∈ I, B i j) (retained : ∀ i ∈ I, R.Holds M dom σ u i) :
    ∀ j, R.Holds M dom σ u j := by
  intro j
  obtain ⟨i, hi, hij⟩ := cover j
  have values : R.ev σ (R.resp i) = R.ev σ (R.resp j) :=
    constant _ _ (.single ⟨i, j, hij, .inl ⟨rfl, rfl⟩⟩)
  rw [R.ev_resp adm i, R.ev_resp adm j] at values
  have responses : (⟨R.var i, M.resp (dom (R.var i)) (R.parents σ i) u (R.var i)⟩ : Σ t, X t) =
      ⟨R.var j, M.resp (dom (R.var j)) (R.parents σ j) u (R.var j)⟩ := by
    apply sigma_resp_congr' M (hB i j hij)
    intro t ht
    unfold parents
    rw [constant _ _ (hS i j hij t ht)]
  have holdsI : (⟨R.var i, M.resp (dom (R.var i)) (R.parents σ i) u (R.var i)⟩ : Σ t, X t) =
      ⟨R.var i, σ i⟩ := by
    rw [R.holds_eq (retained i hi)]
  have final := (responses.symm.trans holdsI).trans values
  exact eq_of_heq (Sigma.mk.inj final).2

/-! ## Satisfiability of the hypotheses -/

theorem iterate_refl (dom : Fin n → Finset (Fin n)) : ∀ k (i : Fin m), R.iterate dom k i i
  | 0, _ => rfl
  | k + 1, i => ⟨iterate_refl dom k i, fun _ _ => .refl⟩

/-- Retaining every equality covers every block. -/
theorem cover_univ (dom : Fin n → Finset (Fin n)) (k : ℕ) :
    ∀ j, ∃ i ∈ (Finset.univ : Finset (Fin m)), R.iterate dom k i j :=
  fun j => ⟨j, Finset.mem_univ j, R.iterate_refl dom k j⟩

end Past

/-- A well-formed PAST representation exists for any variables and queried values. -/
theorem wellFormed_witness [∀ t, Inhabited (X t)] (var : Fin m → Fin n)
    (value : (i : Fin m) → Option (X (var i))) :
    (⟨var, value, fun _ t => .spec ⟨t, default⟩⟩ : Past X m).WellFormed :=
  fun _ _ => rfl

namespace Past

variable (R : Past X m) [∀ t, Inhabited (X t)] {L : Type} {U : L → Type} [DecidableEq L]

/-! ## Proposition 2 -/

variable [∀ t, Fintype (X t)] [∀ t, DecidableEq (X t)] [Fintype L] [∀ l, Fintype (U l)]

/-- **Proposition 2 (`prop: merging`).**  Let `B` be a stable partition of the PAST equalities
that respects the variables (for example the limit of `refine`, `limit_stable`), let `I` contain
one equality of each block, and let `dom v` contain the parents of `v` in the causal diagram but
not `v` (the possible parents in a compatible SCM, `merging_of_compatible`).  Then the ancestral
sum over admissible assignments of the probability of all equalities equals the sum, over the
admissible assignments constant on the final symbol groups, of the probability of the retained
equalities. -/
theorem merging (M : SCM n X L U) {dom : Fin n → Finset (Fin n)}
    (hpa : ∀ v, M.pa v ⊆ dom v) (hself : ∀ v, v ∉ dom v) (hW : R.WellFormed)
    {B : Fin m → Fin m → Prop} (hB : R.Respects B) (hS : R.Stable dom B)
    (I : Finset (Fin m)) (cover : ∀ j, ∃ i ∈ I, B i j) :
    (∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        ∀ i, R.Holds M.toMech dom σ u i) (Classical.decPred _)) =
      ∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        (∀ a b, R.Same B a b → R.ev σ a = R.ev σ b) ∧ ∀ i ∈ I, R.Holds M.toMech dom σ u i)
        (Classical.decPred _) := by
  classical
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold SCM.P
  refine Finset.sum_congr rfl fun u _ => ?_
  have key : (R.Admissible σ ∧ ∀ i, R.Holds M.toMech dom σ u i) ↔
      (R.Admissible σ ∧ (∀ a b, R.Same B a b → R.ev σ a = R.ev σ b) ∧
        ∀ i ∈ I, R.Holds M.toMech dom σ u i) := by
    constructor
    · rintro ⟨adm, holds⟩
      exact ⟨adm, fun a b h => R.same_ev M.toMech hpa hself hW hB hS adm holds h,
        fun i _ => holds i⟩
    · rintro ⟨adm, constant, retained⟩
      exact ⟨adm, R.holds_of_representatives M.toMech hB hS adm constant I cover retained⟩
  split_ifs with h₁ h₂ h₂
  · rfl
  · exact absurd (key.mp h₁) h₂
  · exact absurd (key.mpr h₂) h₁
  · rfl

/-- The limit of the refinement is stable and respects the variables; with `merging` this is
the statement for the output of `merge`. -/
theorem limit_stable (dom : Fin n → Finset (Fin n)) :
    ∃ k ≤ m * m, R.Respects (R.iterate dom k) ∧ R.Stable dom (R.iterate dom k) ∧
      ∀ B, R.Respects B → R.Stable dom B → ∀ i j, B i j → R.iterate dom k i j := by
  obtain ⟨k, bound, stationary⟩ := R.refine_stationary dom
  exact ⟨k, bound, R.iterate_respects dom k, R.stable_of_stationary dom stationary,
    fun _ hB hS => R.stable_le_iterate dom hB hS k⟩

section Compatible

variable {P : PMG n} {M0 : ADMG n}

/-- Proposition 2 for a compatible SCM, with the PAST interventions on the possible parents. -/
theorem merging_of_compatible (hP : IsPAG P M0) (M : SCM n X L U)
    (hc : M.toMech.CompatPAG M0) (hW : R.WellFormed) {B : Fin m → Fin m → Prop}
    (hB : R.Respects B) (hS : R.Stable (possPa P) B) (I : Finset (Fin m))
    (cover : ∀ j, ∃ i ∈ I, B i j) :
    (∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        ∀ i, R.Holds M.toMech (possPa P) σ u i) (Classical.decPred _)) =
      ∑ σ : R.Assignment, @SCM.P n X L U _ _ _ M (fun u => R.Admissible σ ∧
        (∀ a b, R.Same B a b → R.ev σ a = R.ev σ b) ∧
          ∀ i ∈ I, R.Holds M.toMech (possPa P) σ u i) (Classical.decPred _) :=
  R.merging M (pa_subset_possPa hP M.toMech hc) (self_notMem_possPa hP) hW hB hS I cover

end Compatible

end Past
end Mec.CtfMec.Merge
