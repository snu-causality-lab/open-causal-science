import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Tools

set_option linter.unusedSectionVars false

/-!
# The betweenness gadget in the coNP-hardness proof of structural-zero detection

Appendix B.2, Proposition `prop: hardness of structural zero detection`, Eq.
`eq:zero-hardness-six-requirements`.  For distinct `X, Y, Z, W` outside `T`, the event
`ε_t(X, Y, Z, W)` consists of six requirements:

  `Y_{t, X=0, Z=0} = 0`, `Y_{t, X=1, Z=1} = 1`, `X_{t, Y=0} = 0`, `Z_{t, Y=0} = 0`,
  `W_{t, Y=1} = 0`, `W_{t, Y=1, X=0, Z=0} = 1`.

`gadget_between`: at any exogenous value of any recursive SCM satisfying the event, one endpoint
is an ancestor of `Y` and `Y` is an ancestor of the other endpoint, by directed paths whose later
vertices avoid `T` (so `Y` lies between `X` and `Z` in every topological order).  The values are
encoded by two distinguished elements `a ≠ b` of each domain, standing for `0` and `1`.

`gadget_realizable`: the binary equations `l ← 0, y ← l, h ← y, w ← 1 - h` satisfy the event.
-/

open Finset

namespace Mec.CtfMec

open Mec

variable {n : ℕ}

section Gadget

variable {X : Fin n → Type} {L : Type} {U : L → Type} [DecidableEq L] [∀ i, Inhabited (X i)]

/-- The six requirements of `ε_t(x, y, z, w)`, with `zero i` and `one i` the values named `0`
and `1` of variable `i`. -/
def Gadget (M : Mech n X L U) (T : Finset (Fin n)) (t : ∀ i, X i) (zero one : ∀ i, X i)
    (x y z w : Fin n) (u : ∀ l, U l) : Prop :=
  M.resp (insert x (insert z T)) (fun i => if i = x ∨ i = z then zero i else t i) u y = zero y ∧
  M.resp (insert x (insert z T)) (fun i => if i = x ∨ i = z then one i else t i) u y = one y ∧
  M.resp (insert y T) (fun i => if i = y then zero i else t i) u x = zero x ∧
  M.resp (insert y T) (fun i => if i = y then zero i else t i) u z = zero z ∧
  M.resp (insert y T) (fun i => if i = y then one i else t i) u w = zero w ∧
  M.resp (insert y (insert x (insert z T)))
    (fun i => if i = y then one i else if i = x ∨ i = z then zero i else t i) u w = one w

/-- The gadget forces `Y` between `X` and `Z`. -/
theorem gadget_between (M : Mech n X L U) {T : Finset (Fin n)} {t zero one : ∀ i, X i}
    (hzo : ∀ i, zero i ≠ one i) {x y z w : Fin n} (hxy : x ≠ y) (hzy : z ≠ y) (hxz : x ≠ z)
    (hwx : w ≠ x) (hwy : w ≠ y) (hwz : w ≠ z)
    (hT : x ∉ T ∧ y ∉ T ∧ z ∉ T ∧ w ∉ T) {u : ∀ l, U l}
    (h : Gadget M T t zero one x y z w u) :
    (M.diag.AncAvoid T x y ∧ M.diag.AncAvoid T y z) ∨
      (M.diag.AncAvoid T z y ∧ M.diag.AncAvoid T y x) := by
  unfold Gadget at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨hxT, hyT, hzT, -⟩ := hT
  -- (1) the first two requirements force `x` or `z` to reach `y`
  have c1 : M.diag.AncAvoid T x y ∨ M.diag.AncAvoid T z y := by
    by_contra hcon
    have hnx : ¬ M.diag.AncAvoid T x y := fun hh => hcon (Or.inl hh)
    have hnz : ¬ M.diag.AncAvoid T z y := fun hh => hcon (Or.inr hh)
    have hsub : T ⊆ insert x (insert z T) ∩ insert x (insert z T) := fun a ha => by simp [ha]
    have e : M.resp (insert x (insert z T)) (fun i => if i = x ∨ i = z then zero i else t i) u y =
        M.resp (insert x (insert z T)) (fun i => if i = x ∨ i = z then one i else t i) u y := by
      apply Mech.resp_agree u (fun i => i = x ∨ i = z)
      · intro i hi
        have hix : i ≠ x := fun e => hi (Or.inl e)
        have hiz : i ≠ z := fun e => hi (Or.inr e)
        exact ⟨Iff.rfl, fun _ => by simp [hix, hiz]⟩
      · intro d hd hreach
        have hreach' : M.diag.AncAvoid T d y := Reach.mono_avoid hsub hreach
        rcases hd with hd | hd
        · rw [hd] at hreach'
          exact hnx hreach'
        · rw [hd] at hreach'
          exact hnz hreach'
    exact hzo y (h1.symm.trans (e.trans h2))
  -- (2) the last four requirements force `y` to reach `x` or `z`
  have c2 : M.diag.AncAvoid T y x ∨ M.diag.AncAvoid T y z := by
    by_contra hcon
    have hnx : ¬ M.diag.AncAvoid T y x := fun hh => hcon (Or.inl hh)
    have hnz : ¬ M.diag.AncAvoid T y z := fun hh => hcon (Or.inr hh)
    have hsub : T ⊆ insert y T ∩ insert y T := fun a ha => by simp [ha]
    -- fixing `y` at `1` instead of `0` changes no vertex that `y` does not reach
    have agree : ∀ v, ¬ M.diag.AncAvoid T y v →
        M.resp (insert y T) (fun i => if i = y then one i else t i) u v =
          M.resp (insert y T) (fun i => if i = y then zero i else t i) u v := by
      intro v hv
      apply Mech.resp_agree u (fun i => i = y)
      · intro i hi
        have hiy : i ≠ y := hi
        exact ⟨Iff.rfl, fun _ => by simp [hiy]⟩
      · intro d hd hreach
        have hdy : d = y := hd
        rw [hdy] at hreach
        exact hv (Reach.mono_avoid hsub hreach)
    have ex := (agree x hnx).trans h3
    have ez := (agree z hnz).trans h4
    -- so additionally fixing `x, z` at `0` changes nothing under `do(t, y = 1)`
    have e6 : M.resp (insert y (insert x (insert z T)))
        (fun i => if i = y then one i else if i = x ∨ i = z then zero i else t i) u =
        M.resp (insert y T) (fun i => if i = y then one i else t i) u := by
      apply Mech.resp_extend
      · intro a ha
        rcases Finset.mem_insert.mp ha with ha | ha
        · rw [ha]
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ha))
      · intro i hi
        rcases Finset.mem_insert.mp hi with hiy | hiT
        · subst hiy
          simp
        · have hiy : i ≠ y := by
            rintro rfl
            exact hyT hiT
          have hix : i ≠ x := by
            rintro rfl
            exact hxT hiT
          have hiz : i ≠ z := by
            rintro rfl
            exact hzT hiT
          simp [hiy, hix, hiz]
      · intro i hi hiS
        have hiy : i ≠ y := by
          rintro rfl
          exact hiS (Finset.mem_insert_self _ T)
        have hiT : i ∉ T := fun e => hiS (Finset.mem_insert_of_mem e)
        rcases Finset.mem_insert.mp hi with e | h₁
        · exact absurd e hiy
        rcases Finset.mem_insert.mp h₁ with e | h₂
        · rw [e, ex]
          simp [hxy]
        rcases Finset.mem_insert.mp h₂ with e | h₃
        · rw [e, ez]
          simp [hzy]
        · exact absurd h₃ hiT
    exact hzo w (h5.symm.trans ((congrFun e6 w).symm.trans h6))
  -- (3) `y` cannot both reach and be reached from another vertex
  have c3 : ∀ a : Fin n, a ≠ y → M.diag.AncAvoid T a y → ¬ M.diag.AncAvoid T y a :=
    fun a hay h₁ h₂ =>
      lt_asymm (Mech.rank_lt_of_ancAvoid M h₁ hay) (Mech.rank_lt_of_ancAvoid M h₂ (Ne.symm hay))
  rcases c1 with hx | hz
  · rcases c2 with hx' | hz'
    · exact absurd hx' (c3 x hxy hx)
    · exact Or.inl ⟨hx, hz'⟩
  · rcases c2 with hx' | hz'
    · exact Or.inr ⟨hz, hx'⟩
    · exact absurd hz' (c3 z hzy hz)

end Gadget

/-! ## The binary equations realize the gadget -/

namespace GadgetModel

/-- Vertices `L = 0`, `Y = 1`, `H = 2`, `W = 3`; equations `l ← 0, y ← l, h ← y, w ← ¬h`. -/
def G : ADMG 4 where
  dir i j := decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3))
  bi _ _ := false

theorem wf : G.WF := by decide

/-- The deterministic Boolean SCM of Eq. `eq:zero-hardness-binary-equations`. -/
def mech : Mech 4 (fun _ => Bool) (Roots 4) (fun _ => Unit) :=
  Mech.ofADMG G wf
    (fun i z _ => if i = 0 then false else if i = 1 then z 0 else if i = 2 then z 1 else !z 2)
    (by
      intro i x x' u h
      fin_cases i
      · rfl
      · show x 0 = x' 0
        exact h 0 (by decide)
      · show x 1 = x' 1
        exact h 1 (by decide)
      · show (!x 2) = (!x' 2)
        rw [h 2 (by decide)])
    (fun _ _ _ _ _ => rfl)

/-- `ε(L, Y, H, W)` with `T = ∅` holds (the order `X, Y, Z` is `L, Y, H`). -/
theorem realizable :
    Gadget mech ∅ (fun _ => false) (fun _ => false) (fun _ => true) 0 1 2 3 (fun _ => ()) := by
  unfold Gadget
  decide

end GadgetModel

end Mec.CtfMec
