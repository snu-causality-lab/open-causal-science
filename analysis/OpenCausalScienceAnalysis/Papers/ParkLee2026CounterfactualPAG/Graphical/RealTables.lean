import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.FactorId
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.RandomTables
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.SingleValue

/-!
# Random and repeated response tables in the finite SCM

Use the very same uniform function draws as `Zero.rfSCM` for a second SCM
on the same diagram. Each equation in the second model reads a fixed row.
A separate permutation for each vector of input rows identifies the two
`FactorId.fixP` sums, including all observational and interventional Q cells.
Distinct required values of a variable force the second PAST sum to vanish.
-/

namespace Mec.CtfMec.RealTables

open Mec Mec.CtfMec.Merge Mec.CtfMec.Zero LabLean.Pmg

variable {n m : ℕ} {X : Fin n → Type}

abbrev Row (G : ADMG n) (X : Fin n → Type) (i : Fin n) := (j : PaT G i) → X j.1

def table (G : ADMG n) (u : ∀ l, RootU G X l) (i : Fin n) : Row G X i → X i :=
  u (.inl i)

variable [∀ i, Inhabited (X i)]

def baseRow (G : ADMG n) (X : Fin n → Type) [∀ i, Inhabited (X i)] (i : Fin n) :
    Row G X i := fun _ => default

def atRow (G : ADMG n) (p : Fin n → ∀ i, X i) (i : Fin n) : Row G X i :=
  fun j => p i j.1

/-- Each vertex ignores its parents and reads one row of its own table.
The declared parent sets and exogenous scopes are unchanged. -/
def repeatMech (G : ADMG n) (hG : G.WF) : Mech n X (Roots n) (RootU G X) :=
  Mech.ofADMG G hG (fun i _ u => table G u i (baseRow G X i))
    (fun _ _ _ _ _ => rfl)
    (fun i _ u u' h => by
      have e : u (.inl i) = u' (.inl i) := h (.inl i) (Finset.mem_insert_self _ _)
      exact congrArg (fun f : Row G X i → X i => f (baseRow G X i)) e)

variable [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

noncomputable def repeatSCM (G : ADMG n) (hG : G.WF) : SCM n X (Roots n) (RootU G X) :=
  { rfSCM G hG with toMech := repeatMech G hG }

theorem repeat_diag (G : ADMG n) (hG : G.WF) :
    (repeatSCM (X := X) G hG).toMech.diag = G := by
  show (repeatMech (X := X) G hG).diag = G
  unfold repeatMech
  exact Mech.ofADMG_diag _ _ _ _ _

/-- Transpose the chosen input and the fixed input in every table.
The pair roots are left alone. -/
def exchange (G : ADMG n) (p : Fin n → ∀ i, X i) (u : ∀ l, RootU G X l) :
    ∀ l, RootU G X l
  | .inl i => show Row G X i → X i from fun x =>
      table G u i (RandomTables.swapRow (baseRow G X i) (atRow G p i) x)
  | .inr e => u (.inr e)

omit [∀ i, Fintype (X i)] in
theorem exchange_twice (G : ADMG n) (p : Fin n → ∀ i, X i) (u : ∀ l, RootU G X l) :
    exchange G p (exchange G p u) = u := by
  funext l
  cases l with
  | inl i =>
    show table G (exchange G p (exchange G p u)) i = table G u i
    funext x
    exact congrArg (table G u i) (RandomTables.swap_twice (baseRow G X i) (atRow G p i) x)
  | inr _ => rfl

def perm (G : ADMG n) (p : Fin n → ∀ i, X i) : Equiv.Perm (∀ l, RootU G X l) where
  toFun := exchange G p
  invFun := exchange G p
  left_inv := exchange_twice G p
  right_inv := exchange_twice G p

theorem read_after_swap (G : ADMG n) (hG : G.WF) (p : Fin n → ∀ i, X i)
    (u : ∀ l, RootU G X l) (i : Fin n) :
    (repeatSCM G hG).toMech.f i (p i) (perm G p u) = (rfSCM G hG).toMech.f i (p i) u :=
  congrArg (table G u i) (RandomTables.swap_default (baseRow G X i) (atRow G p i))

/-- One input row per vertex is enough. The different vertices need not
receive the same assignment. Each draw has the same mass after permutation. -/
theorem fixP_eq (G : ADMG n) (hG : G.WF) (p : Fin n → ∀ i, X i) (v : ∀ i, X i)
    (A : Finset (Fin n)) :
    FactorId.fixP (rfSCM G hG) p v A = FactorId.fixP (repeatSCM G hG) p v A := by
  unfold FactorId.fixP SCM.P
  apply Fintype.sum_equiv (perm G p)
  intro u
  have same : (∀ i ∈ A, (rfSCM G hG).toMech.f i (p i) u = v i) ↔
      (∀ i ∈ A, (repeatSCM G hG).toMech.f i (p i) (perm G p u) = v i) := by
    apply forall₂_congr
    intro i _
    rw [read_after_swap]
  by_cases h : ∀ i ∈ A, (rfSCM G hG).toMech.f i (p i) u = v i
  · have mass : (rfSCM G hG).prob u = (repeatSCM G hG).prob (perm G p u) := rfl
    rw [ite_eq_left h, ite_eq_left (same.mp h), mass]
  · rw [ite_eq_right h, ite_eq_right (mt same.mpr h)]

/-- Includes the observed joint distribution at A = univ. -/
theorem Q_eq (G : ADMG n) (hG : G.WF) (A : Finset (Fin n)) (v : ∀ i, X i) :
    (rfSCM G hG).Q A v = (repeatSCM G hG).Q A v := by
  rw [FactorId.Q_eq_fixP, FactorId.Q_eq_fixP]
  exact fixP_eq G hG _ _ _

theorem repeat_Q_pos (G : ADMG n) (hG : G.WF) (v : ∀ i, X i) :
    0 < (repeatSCM G hG).Q Finset.univ v := by
  rw [← Q_eq]
  exact FactorId.rf_Q_pos G hG v

variable {R : Past X m} {P : PMG n} {M0 : ADMG n}

/-- All nonintervened responses of each vertex agree on a common draw.
Consequently no admissible assignment can meet distinct requirements. -/
theorem repeat_pastSum_zero (hP : IsPAG P M0) (diff : SingleValue.DifferentRequired R)
    (G : ADMG n) (hG : G.WF) : pastSum R P (repeatSCM G hG) = 0 := by
  by_contra hne
  obtain ⟨σ, u, adm, holds⟩ := exists_of_pastSum_ne_zero hne
  refine (SingleValue.single_iff_exists (R := R)).mpr ?_ diff
  refine ⟨fun i => table G u i (baseRow G X i), ?_⟩
  intro i y hy
  have hi := R.holds_eq (holds i)
  rw [Mech.resp_of_not_mem (self_notMem_possPa hP _)] at hi
  exact hi.trans (adm i y hy)

/-- Any nonzero witness, even one lacking observational positivity, yields a
pair of positive compatible SCMs with equal Q cells and different PAST sums. -/
theorem separating_pair (hP : IsPAG P M0) (diff : SingleValue.DifferentRequired R)
    {L : Type} {U : L → Type} [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
    (S : SCM n X L U) (hc : S.toMech.CompatPAG M0) (hne : pastSum R P S ≠ 0) :
    ∃ A B : SCM n X (Roots n) (RootU S.toMech.diag X),
      A.toMech.CompatPAG M0 ∧ B.toMech.CompatPAG M0 ∧
      (∀ v, 0 < A.Q Finset.univ v) ∧ (∀ v, 0 < B.Q Finset.univ v) ∧
      (∀ C v, A.Q C v = B.Q C v) ∧ 0 < pastSum R P A ∧ pastSum R P B = 0 := by
  obtain ⟨σ, u, adm, holds⟩ := exists_of_pastSum_ne_zero hne
  have cons := consistent_of_holds hP S.toMech hc holds
  have hG := S.toMech.diag_wf
  have hmag : MEC M0 S.toMech.diag.mag := hc
  refine ⟨rfSCM _ hG, repeatSCM _ hG, rf_compat _ hG hmag, ?_, FactorId.rf_Q_pos _ hG,
    repeat_Q_pos _ hG, Q_eq _ hG, rf_pastSum_pos hP hG hmag adm cons,
    repeat_pastSum_zero hP diff _ hG⟩
  show MEC M0 (repeatSCM (X := X) S.toMech.diag hG).toMech.diag.mag
  rw [repeat_diag]
  exact hmag

/-- Identifiability of this PAST sum in the finite, observationally positive
SCMs compatible with the class. The two root systems may differ. -/
def Identified (R : Past X m) (P : PMG n) (M0 : ADMG n) : Prop :=
  ∀ (L : Type) (U : L → Type) [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
    (A : SCM n X L U) (K : Type) (W : K → Type) [Fintype K] [DecidableEq K]
    [∀ l, Fintype (W l)] (B : SCM n X K W),
    A.toMech.CompatPAG M0 → B.toMech.CompatPAG M0 →
    (∀ v, 0 < A.Q Finset.univ v) → (∀ v, 0 < B.Q Finset.univ v) →
    (∀ v, A.Q Finset.univ v = B.Q Finset.univ v) → pastSum R P A = pastSum R P B

/-- With two distinct requirements for the same variable, identification
is equivalent to vanishing in every compatible SCM on the given domains. -/
theorem identified_iff_zero (hP : IsPAG P M0) (diff : SingleValue.DifferentRequired R) :
    Identified R P M0 ↔
    ∀ (L : Type) (U : L → Type) [Fintype L] [DecidableEq L] [∀ l, Fintype (U l)]
      (S : SCM n X L U), S.toMech.CompatPAG M0 → pastSum R P S = 0 := by
  constructor
  · intro hid L U _ _ _ S hc
    by_contra hne
    obtain ⟨A, B, ha, hb, pa, pb, eq, pos, zero⟩ := separating_pair hP diff S hc hne
    exact (ne_of_gt pos) ((hid _ _ A _ _ B ha hb pa pb (eq Finset.univ)).trans zero)
  · intro hz L U _ _ _ A K W _ _ _ B ha hb _ _ _
    exact (hz _ _ A ha).trans (hz _ _ B hb).symm

end Mec.CtfMec.RealTables
