import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Figures
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Bridge.MecCtf.Pag

set_option linter.unusedSectionVars false

/-!
# Lemma 4 (`lem:prop1 in jaber2019`): c-components lie in pc-components

Source: `sections/03.Counterfactual_Identification.tex`, Section 3.2, manuscript `40459ca`:
"For `T ⊆ V` and `T ∈ T`, `cc(T)_{G[T]} ⊆ pc(T)_{P[T]}`" (Proposition 1 of Jaber, Zhang and
Bareinboim 2019).  The pc-component `pc(t)_{P[T]}` contains `t` and the vertices joined to it by
a collider path in `P[T]` without visible edges, with visibility evaluated in `P`
(`Mec.PMGVis.PCRel`); the c-component `cc(t)_{G[T]}` contains the vertices joined to `t` by a
bidirected path of the causal diagram inside `T`.

The proof is the shared CTF theorem
`CtfLean.PAGSemanticCircleBuckets.finite_actual_class_districts_in_original_pc` read through the
bridge `LabLean.Bridge.MecCtf.cc_subset_pc` (`Support/Bridge/MecCtf/Pag.lean`), which
identifies the PAG marks, the visibility test and the pc relation of the `Mec` model with the
invariant marks, `InvariantVisibility` and `PcRelated` of the CTF model.
-/

namespace Mec.CtfMec

open Mec Mec.PMGVis

variable {n : ℕ}

/-- `cc(t)_{G[T]}`: the vertices joined to `t ∈ T` by a bidirected path of the causal diagram
inside `T`. -/
def cc {X : Fin n → Type} {L : Type} {U : L → Type} [DecidableEq L] (M : Mech n X L U)
    (T : Finset (Fin n)) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => t ∈ T ∧ Reach M.diag.bi (Finset.univ \ T) t w

/-- `pc(t)_{P[T]}`, visibility evaluated in `P`. -/
def pc (P : PMG n) (T : Finset (Fin n)) (t : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun w => PCRel P T t w

/-- **Lemma 4** (Jaber, Zhang and Bareinboim 2019, Prop. 1).  In every SCM compatible with the
PAG, `cc(t)_{G[T]} ⊆ pc(t)_{P[T]}` for every `T` and `t ∈ T`. -/
theorem cc_subset_pc {P : PMG n} {M0 : ADMG n} (hP : IsPAG P M0) {X : Fin n → Type} {L : Type}
    {U : L → Type} [DecidableEq L] (M : Mech n X L U) (hc : M.CompatPAG M0)
    (T : Finset (Fin n)) (t : Fin n) : cc M T t ⊆ pc P T t := by
  intro w hw
  simp only [cc, pc, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
  exact LabLean.Bridge.MecCtf.cc_subset_pc hP M hc T hw.1 hw.2

/-! ## Satisfiability of the hypotheses -/

namespace Fig2

/-- The causal diagram `G` of Figure 2 as a mechanism with one-point domains. -/
def mech : Mech 4 (fun _ => Unit) (Roots 4) (fun _ => Unit) :=
  Mech.ofADMG G G_wf (fun _ _ _ => ()) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ => rfl)

theorem mech_diag : mech.diag = G := Mech.ofADMG_diag G G_wf _ _ _

/-- The mechanism of Figure 2 is compatible with the PAG `P` (its induced MAG is `M₂`). -/
theorem mech_compat : mech.CompatPAG M2 := by
  show MEC M2 mech.diag.mag
  rw [mech_diag, induces_M2]
  exact MEC.refl M2_isMAG

/-- The hypotheses of Lemma 4 hold for Figure 2. -/
theorem cc_subset_pc_witness : IsPAG P M2 ∧ mech.CompatPAG M2 := ⟨isPAG, mech_compat⟩

end Fig2

end Mec.CtfMec
