import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.Probability.Independence.Conditional
import Mathlib.Probability.Kernel.CondDistrib

/-!
# Measure-theoretic conditional mutual information of random variables

For a finite measure `P` on a measurable space `Ω` and random variables `X : Ω → α`,
`Y : Ω → β`, `Z : Ω → γ` with standard Borel `α`, `β`, the conditional mutual information is

`condMI P X Y Z = klDiv (law of (Z, X, Y)) (law of Z ⊗ₘ (condDistrib X Z ×ₖ condDistrib Y Z))`,

a value in `[0, ∞]` (Mathlib's `klDiv`; regular conditional distributions exist because the
codomains of `X` and `Y` are standard Borel).  The reference measure draws `X` and `Y`
independently from their conditional distributions given `Z`.

Main results (all without finiteness assumptions):

* `condMI_symm`: `I(X;Y|Z) = I(Y;X|Z)`;
* `condMI_chain`: the chain rule `I((X,X');Y|Z) = I(X;Y|Z) + I(X';Y|(Z,X))`, from Mathlib's chain
  rule `klDiv_compProd_eq_add`;
* `condMI_comp_left_le`: data processing `I(f∘X;Y|Z) ≤ I(X;Y|Z)`, from `klDiv_map_le`;
* `condMI_congr_left`, `condMI_congr_cond`: invariance under measurable recodings of a variable
  (maps in both directions);
* `condMI_eq_zero_iff`: `I(X;Y|Z) = 0` iff `X` and `Y` are conditionally independent given `Z`
  in Mathlib's sense (`X ⟂ᵢ[Z, hZ; P] Y`), when the sample space is standard Borel;
* `condMI_eq_zero_of_comp`: `I(X;Y|Z) = 0` when `X` is a measurable function of `Z`.
-/

open MeasureTheory ProbabilityTheory InformationTheory

open scoped ENNReal

namespace Mec.CommonOpt

/-! ## Kullback–Leibler divergence under measurable recodings -/

section KL

variable {𝓧 𝓨 : Type*} {m𝓧 : MeasurableSpace 𝓧} {m𝓨 : MeasurableSpace 𝓨}

/-- The Kullback–Leibler divergence is invariant under a measurable map with a measurable left
inverse (data processing in both directions). -/
lemma klDiv_map_of_leftInverse {μ ν : Measure 𝓧} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : 𝓧 → 𝓨} {g : 𝓨 → 𝓧} (hf : Measurable f) (hg : Measurable g)
    (hgf : ∀ x, g (f x) = x) : klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν hf) ?_
  have h := klDiv_map_le (μ.map f) (ν.map f) hg
  have hid : g ∘ f = id := funext hgf
  rwa [Measure.map_map hg hf, Measure.map_map hg hf, hid, Measure.map_id, Measure.map_id] at h

end KL

/-! ## Kernel identities -/

section Kernel

variable {α β γ δ : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ}

/-- The product kernel is the composition-product with a kernel ignoring the middle variable. -/
lemma compProd_prodMkRight_eq_prod (κ : Kernel α β) [IsSFiniteKernel κ] (η : Kernel α γ)
    [IsSFiniteKernel η] : κ ⊗ₖ Kernel.prodMkRight β η = κ ×ₖ η := by
  ext a s hs
  rw [Kernel.compProd_apply hs, Kernel.prod_apply' _ _ _ hs]
  rfl

/-- `(μ ⊗ₘ κ) ⊗ₘ prodMkRight η` is `μ ⊗ₘ (κ ×ₖ η)` up to reassociation. -/
lemma compProd_compProd_prodMkRight (μ : Measure α) [SFinite μ] (κ : Kernel α β)
    [IsSFiniteKernel κ] (η : Kernel α γ) [IsSFiniteKernel η] :
    μ ⊗ₘ κ ⊗ₘ Kernel.prodMkRight β η =
      (μ ⊗ₘ (κ ×ₖ η)).map (fun p : α × β × γ => ((p.1, p.2.1), p.2.2)) := by
  rw [← compProd_prodMkRight_eq_prod, ← Measure.compProd_assoc]
  rfl

/-- Composition-product with a pushforward measure on the left. -/
lemma map_compProd_eq (μ : Measure α) [SFinite μ] {f : α → γ} (hf : Measurable f)
    (κ : Kernel γ β) [IsSFiniteKernel κ] :
    (μ.map f) ⊗ₘ κ = (μ ⊗ₘ κ.comap f hf).map (Prod.map f id) := by
  ext s hs
  rw [Measure.map_apply (hf.prodMap measurable_id) hs, Measure.compProd_apply hs,
    Measure.compProd_apply (hs.preimage (hf.prodMap measurable_id)),
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

end Kernel

/-! ## Changing the conditioning variable -/

section Recoding

variable {Ω α β γ δ : Type*} {mΩ : MeasurableSpace Ω} {mα : MeasurableSpace α}
  {mβ : MeasurableSpace β} {mγ : MeasurableSpace γ} {mδ : MeasurableSpace δ}

/-- If `Z' = f ∘ Z` and `Z = g ∘ Z'`, composition-products over the law of `Z'` with kernels
factoring through `g` are pushforwards of composition-products over the law of `Z`. -/
lemma map_compProd_comap_of_comp {P : Measure Ω} [SFinite P] {Z : Ω → γ} {Z' : Ω → δ}
    {f : γ → δ} {g : δ → γ} (hZ : Measurable Z) (hZ' : Measurable Z') (hf : Measurable f)
    (hg : Measurable g) (h1 : ∀ ω, Z' ω = f (Z ω)) (h2 : ∀ ω, Z ω = g (Z' ω))
    (κ : Kernel γ β) [IsSFiniteKernel κ] :
    (P.map Z') ⊗ₘ κ.comap g hg = ((P.map Z) ⊗ₘ κ).map (Prod.map f id) := by
  have hk : (κ.comap g hg).comap Z' hZ' = κ.comap Z hZ := by
    ext1 ω
    rw [Kernel.comap_apply, Kernel.comap_apply, Kernel.comap_apply, ← h2 ω]
  rw [map_compProd_eq P hZ', hk, map_compProd_eq P hZ,
    Measure.map_map (hf.prodMap measurable_id) (hZ.prodMap measurable_id)]
  congr 1
  funext p
  exact Prod.ext (h1 p.1) rfl

variable [StandardBorelSpace α] [Nonempty α]

/-- The conditional distribution given a recoded conditioning variable. -/
lemma condDistrib_comp_cond {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → α} {Z : Ω → γ}
    {Z' : Ω → δ} {f : γ → δ} {g : δ → γ} (hX : Measurable X) (hZ : Measurable Z)
    (hZ' : Measurable Z') (hf : Measurable f) (hg : Measurable g) (h1 : ∀ ω, Z' ω = f (Z ω))
    (h2 : ∀ ω, Z ω = g (Z' ω)) :
    condDistrib X Z' P =ᵐ[P.map Z'] (condDistrib X Z P).comap g hg := by
  refine condDistrib_ae_eq_of_measure_eq_compProd hZ'.aemeasurable hX.aemeasurable ?_
  rw [map_compProd_comap_of_comp hZ hZ' hf hg h1 h2,
    compProd_map_condDistrib hZ.aemeasurable hX.aemeasurable,
    Measure.map_map (hf.prodMap measurable_id) (hZ.prodMk hX)]
  congr 1
  funext ω
  exact Prod.ext (h1 ω) rfl

end Recoding

/-! ## Conditional mutual information -/

section CondMI

variable {Ω α α' β γ δ : Type*} {mΩ : MeasurableSpace Ω}
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace α'] [StandardBorelSpace α'] [Nonempty α']
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  [MeasurableSpace γ] [MeasurableSpace δ]

/-- Conditional mutual information `I(X;Y|Z) ∈ [0,∞]` under `P`: the Kullback–Leibler
divergence between the joint law of `(Z, X, Y)` and the law that draws `X` and `Y`
independently from their regular conditional distributions given `Z`. -/
noncomputable def condMI (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : ℝ≥0∞ :=
  klDiv (P.map (fun ω => (Z ω, X ω, Y ω)))
    (P.map Z ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P))

variable (P : Measure Ω) [IsFiniteMeasure P]

/-- Conditional mutual information as a conditional Kullback–Leibler divergence:
`I(X;Y|Z) = KL(P_{(Z,X),Y} ‖ P_{(Z,X)} ⊗ P_{Y|Z})`. -/
lemma condMI_eq_klDiv_prodMkRight {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) :
    condMI P X Y Z = klDiv (P.map (fun ω => ((Z ω, X ω), Y ω)))
      (P.map (fun ω => (Z ω, X ω)) ⊗ₘ Kernel.prodMkRight α (condDistrib Y Z P)) := by
  rw [← compProd_map_condDistrib hZ.aemeasurable hX.aemeasurable,
    compProd_compProd_prodMkRight]
  have hf : Measurable (fun p : γ × α × β => ((p.1, p.2.1), p.2.2)) := by fun_prop
  have hg : Measurable (fun q : (γ × α) × β => (q.1.1, (q.1.2, q.2))) := by fun_prop
  have h1 : P.map (fun ω => ((Z ω, X ω), Y ω)) =
      (P.map (fun ω => (Z ω, X ω, Y ω))).map (fun p : γ × α × β => ((p.1, p.2.1), p.2.2)) := by
    rw [Measure.map_map hf (hZ.prodMk (hX.prodMk hY))]
    rfl
  rw [h1, klDiv_map_of_leftInverse hf hg (fun _ => rfl)]
  rfl

/-- Symmetry of conditional mutual information. -/
theorem condMI_symm {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : Measurable X) (hY : Measurable Y)
    (hZ : Measurable Z) : condMI P X Y Z = condMI P Y X Z := by
  have hs : Measurable (Prod.map (id : γ → γ) (Prod.swap : α × β → β × α)) :=
    measurable_id.prodMap measurable_swap
  have h1 : P.map (fun ω => (Z ω, Y ω, X ω)) =
      (P.map (fun ω => (Z ω, X ω, Y ω))).map (Prod.map id Prod.swap) := by
    rw [Measure.map_map hs (hZ.prodMk (hX.prodMk hY))]
    rfl
  have h2 : P.map Z ⊗ₘ (condDistrib Y Z P ×ₖ condDistrib X Z P) =
      (P.map Z ⊗ₘ (condDistrib X Z P ×ₖ condDistrib Y Z P)).map (Prod.map id Prod.swap) := by
    rw [← Kernel.map_prod_swap (condDistrib X Z P) (condDistrib Y Z P),
      Measure.compProd_map measurable_swap]
  unfold condMI
  rw [h1, h2, klDiv_map_of_leftInverse hs (measurable_id.prodMap measurable_swap)
    (fun _ => rfl)]

/-- Data processing in the first argument: `I(f ∘ X; Y | Z) ≤ I(X; Y | Z)`. -/
theorem condMI_comp_left_le {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (hX : Measurable X)
    (hY : Measurable Y) (hZ : Measurable Z) {f : α → α'} (hf : Measurable f) :
    condMI P (f ∘ X) Y Z ≤ condMI P X Y Z := by
  have hm : Measurable (Prod.map (id : γ → γ) (Prod.map f (id : β → β))) :=
    measurable_id.prodMap (hf.prodMap measurable_id)
  have h1 : P.map (fun ω => (Z ω, (f ∘ X) ω, Y ω)) =
      (P.map (fun ω => (Z ω, X ω, Y ω))).map (Prod.map id (Prod.map f id)) := by
    rw [Measure.map_map hm (hZ.prodMk (hX.prodMk hY))]
    rfl
  have h2 : condDistrib (f ∘ X) Z P ×ₖ condDistrib Y Z P =ᵐ[P.map Z]
      (condDistrib X Z P ×ₖ condDistrib Y Z P).map (Prod.map f id) := by
    filter_upwards [condDistrib_comp hZ.aemeasurable hX.aemeasurable hf] with z hz
    rw [← Kernel.map_prod_eq _ _ hf, Kernel.prod_apply, Kernel.prod_apply, hz]
  unfold condMI
  rw [h1, Measure.compProd_congr h2, Measure.compProd_map (hf.prodMap measurable_id)]
  exact klDiv_map_le _ _ hm

/-- Invariance under a measurable recoding of the first argument. -/
theorem condMI_congr_left {X : Ω → α} {X' : Ω → α'} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hX' : Measurable X') (hY : Measurable Y) (hZ : Measurable Z)
    {f : α → α'} {g : α' → α} (hf : Measurable f) (hg : Measurable g)
    (h1 : ∀ ω, X' ω = f (X ω)) (h2 : ∀ ω, X ω = g (X' ω)) :
    condMI P X' Y Z = condMI P X Y Z := by
  have e1 : X' = f ∘ X := funext h1
  have e2 : X = g ∘ X' := funext h2
  refine le_antisymm ?_ ?_
  · calc condMI P X' Y Z = condMI P (f ∘ X) Y Z := by rw [← e1]
      _ ≤ condMI P X Y Z := condMI_comp_left_le P hX hY hZ hf
  · calc condMI P X Y Z = condMI P (g ∘ X') Y Z := by rw [← e2]
      _ ≤ condMI P X' Y Z := condMI_comp_left_le P hX' hY hZ hg

/-- Recoding the conditioning variable (maps in both directions) can only decrease the
information; see `condMI_congr_cond` for equality. -/
theorem condMI_comp_cond_le {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {Z' : Ω → δ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hZ' : Measurable Z')
    {f : γ → δ} {g : δ → γ} (hf : Measurable f) (hg : Measurable g)
    (h1 : ∀ ω, Z' ω = f (Z ω)) (h2 : ∀ ω, Z ω = g (Z' ω)) :
    condMI P X Y Z' ≤ condMI P X Y Z := by
  have hXk := condDistrib_comp_cond (P := P) hX hZ hZ' hf hg h1 h2
  have hYk := condDistrib_comp_cond (P := P) hY hZ hZ' hf hg h1 h2
  have hk : condDistrib X Z' P ×ₖ condDistrib Y Z' P =ᵐ[P.map Z']
      (condDistrib X Z P ×ₖ condDistrib Y Z P).comap g hg := by
    filter_upwards [hXk, hYk] with z hx hy
    rw [Kernel.comap_prod, Kernel.prod_apply, Kernel.prod_apply, hx, hy]
  have h3 : P.map (fun ω => (Z' ω, X ω, Y ω)) =
      (P.map (fun ω => (Z ω, X ω, Y ω))).map (Prod.map f id) := by
    rw [Measure.map_map (hf.prodMap measurable_id) (hZ.prodMk (hX.prodMk hY))]
    congr 1
    funext ω
    exact Prod.ext (h1 ω) rfl
  unfold condMI
  rw [h3, Measure.compProd_congr hk, map_compProd_comap_of_comp hZ hZ' hf hg h1 h2]
  exact klDiv_map_le _ _ (hf.prodMap measurable_id)

/-- Invariance under a measurable recoding of the conditioning variable. -/
theorem condMI_congr_cond {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {Z' : Ω → δ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) (hZ' : Measurable Z')
    {f : γ → δ} {g : δ → γ} (hf : Measurable f) (hg : Measurable g)
    (h1 : ∀ ω, Z' ω = f (Z ω)) (h2 : ∀ ω, Z ω = g (Z' ω)) :
    condMI P X Y Z' = condMI P X Y Z :=
  le_antisymm (condMI_comp_cond_le P hX hY hZ hZ' hf hg h1 h2)
    (condMI_comp_cond_le P hX hY hZ' hZ hg hf h2 h1)

/-- **Chain rule**: `I((X,X');Y|Z) = I(X;Y|Z) + I(X';Y|(Z,X))`. -/
theorem condMI_chain {X : Ω → α} {X' : Ω → α'} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hX' : Measurable X') (hY : Measurable Y) (hZ : Measurable Z) :
    condMI P (fun ω => (X ω, X' ω)) Y Z =
      condMI P X Y Z + condMI P X' Y (fun ω => (Z ω, X ω)) := by
  have hW : Measurable (fun ω => (Z ω, X ω)) := hZ.prodMk hX
  have hV : Measurable (fun ω => ((Z ω, X ω), Y ω)) := hW.prodMk hY
  have he₁ : Measurable (fun p : (γ × (α × α')) × β => (((p.1.1, p.1.2.1), p.2), p.1.2.2)) := by
    fun_prop
  have hg₁ : Measurable (fun q : ((γ × α) × β) × α' => ((q.1.1.1, (q.1.1.2, q.2)), q.1.2)) := by
    fun_prop
  have ha : Measurable (fun q : (γ × α) × α' => (q.1.1, (q.1.2, q.2))) := by fun_prop
  -- the joint law, rearranged to `((Z, X), Y), X'`
  have hL : (P.map (fun ω => ((Z ω, (X ω, X' ω)), Y ω))).map
        (fun p : (γ × (α × α')) × β => (((p.1.1, p.1.2.1), p.2), p.1.2.2)) =
      P.map (fun ω => ((Z ω, X ω), Y ω)) ⊗ₘ condDistrib X' (fun ω => ((Z ω, X ω), Y ω)) P := by
    rw [Measure.map_map he₁ ((hZ.prodMk (hX.prodMk hX')).prodMk hY),
      compProd_map_condDistrib hV.aemeasurable hX'.aemeasurable]
    rfl
  -- the reference law, rearranged the same way
  have hjoint : P.map (fun ω => (Z ω, (X ω, X' ω))) =
      (P.map (fun ω => (Z ω, X ω)) ⊗ₘ condDistrib X' (fun ω => (Z ω, X ω)) P).map
        (fun q : (γ × α) × α' => (q.1.1, (q.1.2, q.2))) := by
    rw [compProd_map_condDistrib hW.aemeasurable hX'.aemeasurable,
      Measure.map_map ha (hW.prodMk hX')]
    rfl
  have hcomap : (Kernel.prodMkRight (α × α') (condDistrib Y Z P)).comap
        (fun q : (γ × α) × α' => (q.1.1, (q.1.2, q.2))) ha =
      Kernel.prodMkRight α' (Kernel.prodMkRight α (condDistrib Y Z P)) := by
    ext1 q
    rfl
  have hR : (P.map (fun ω => (Z ω, (X ω, X' ω))) ⊗ₘ
        Kernel.prodMkRight (α × α') (condDistrib Y Z P)).map
        (fun p : (γ × (α × α')) × β => (((p.1.1, p.1.2.1), p.2), p.1.2.2)) =
      P.map (fun ω => (Z ω, X ω)) ⊗ₘ Kernel.prodMkRight α (condDistrib Y Z P) ⊗ₘ
        Kernel.prodMkRight β (condDistrib X' (fun ω => (Z ω, X ω)) P) := by
    rw [hjoint, map_compProd_eq _ ha, hcomap, compProd_compProd_prodMkRight,
      compProd_compProd_prodMkRight,
      ← Kernel.map_prod_swap (condDistrib X' (fun ω => (Z ω, X ω)) P)
        (Kernel.prodMkRight α (condDistrib Y Z P)),
      Measure.compProd_map measurable_swap, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  -- assemble with the chain rule for `klDiv`
  rw [condMI_eq_klDiv_prodMkRight P (hX.prodMk hX') hY hZ,
    condMI_eq_klDiv_prodMkRight P hX hY hZ, condMI_symm P hX' hY hW,
    condMI_eq_klDiv_prodMkRight P hY hX' hW,
    ← klDiv_map_of_leftInverse he₁ hg₁ (fun _ => rfl), hL, hR, klDiv_compProd_eq_add,
    compProd_map_condDistrib hV.aemeasurable hX'.aemeasurable]

/-- Vanishing characterizes conditional independence (Mathlib's `CondIndepFun`), when the sample
space is standard Borel. -/
theorem condMI_eq_zero_iff [StandardBorelSpace Ω] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z) :
    condMI P X Y Z = 0 ↔ X ⟂ᵢ[Z, hZ; P] Y := by
  rw [condIndepFun_iff_map_prod_eq_prod_condDistrib_prod_condDistrib hX hY hZ, condMI,
    klDiv_eq_zero_iff, Measure.compProd_eq_comp_prod]

/-- Conditional independence gives zero conditional mutual information. -/
theorem condMI_eq_zero_of_condIndepFun [StandardBorelSpace Ω] {X : Ω → α} {Y : Ω → β}
    {Z : Ω → γ} (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (h : X ⟂ᵢ[Z, hZ; P] Y) : condMI P X Y Z = 0 :=
  (condMI_eq_zero_iff P hX hY hZ).2 h

/-- A measurable function of the conditioning variable carries no conditional information. -/
theorem condMI_eq_zero_of_comp [StandardBorelSpace Ω] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hY : Measurable Y) (hZ : Measurable Z) {f : γ → α} (hf : Measurable f)
    (hXf : ∀ ω, X ω = f (Z ω)) : condMI P X Y Z = 0 := by
  have hXeq : X = f ∘ Z := funext hXf
  have hX : Measurable X := by rw [hXeq]; exact hf.comp hZ
  rw [condMI_eq_zero_iff P hX hY hZ]
  have hXc : Measurable[MeasurableSpace.comap Z inferInstance] X := by
    rw [hXeq]; exact hf.comp (comap_measurable Z)
  exact condIndepFun_of_measurable_left hXc hY

/-! ## A constant conditioning variable -/

/-- Conditioning on a constant: the regular conditional distribution is the law. -/
lemma condDistrib_unit_apply [IsProbabilityMeasure P] {X : Ω → α} (hX : Measurable X) :
    condDistrib X (fun _ => ()) P () = P.map X := by
  have hZ : P.map (fun _ : Ω => ()) = Measure.dirac () := by
    rw [Measure.map_const, measure_univ, one_smul]
  have h := condDistrib_ae_eq_of_measure_eq_compProd (μ := P) (X := fun _ : Ω => ())
    (Y := X) aemeasurable_const hX.aemeasurable (κ := Kernel.const Unit (P.map X)) (by
      rw [hZ, Measure.dirac_unit_compProd, Kernel.const_apply,
        Measure.map_map measurable_prodMk_left hX]
      rfl)
  rw [hZ, Filter.EventuallyEq, ae_dirac_eq, Filter.eventually_pure] at h
  rw [h, Kernel.const_apply]

/-- With a constant conditioning variable, conditional mutual information is the mutual
information `KL(P_{(X,Y)} ‖ P_X ⊗ P_Y)`. -/
theorem condMI_unit [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} (hX : Measurable X)
    (hY : Measurable Y) :
    condMI P X Y (fun _ => ()) =
      klDiv (P.map (fun ω => (X ω, Y ω))) ((P.map X).prod (P.map Y)) := by
  have hZ : P.map (fun _ : Ω => ()) = Measure.dirac () := by
    rw [Measure.map_const, measure_univ, one_smul]
  have h1 : P.map (fun ω => ((), X ω, Y ω)) =
      (P.map (fun ω => (X ω, Y ω))).map (Prod.mk ()) := by
    rw [Measure.map_map measurable_prodMk_left (hX.prodMk hY)]
    rfl
  have h2 : P.map (fun _ : Ω => ()) ⊗ₘ (condDistrib X (fun _ => ()) P ×ₖ
      condDistrib Y (fun _ => ()) P) = ((P.map X).prod (P.map Y)).map (Prod.mk ()) := by
    rw [hZ, Measure.dirac_unit_compProd, Kernel.prod_apply, condDistrib_unit_apply P hX,
      condDistrib_unit_apply P hY]
  unfold condMI
  rw [h1, h2, klDiv_map_of_leftInverse measurable_prodMk_left measurable_snd (fun _ => rfl)]

end CondMI

end Mec.CommonOpt
