import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RationalWitnessWeights
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CliqueRootRecording
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.FiniteProductLaw
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.RealWeights
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! Four response-table states give a positive, same-hard-kernel
counterpair when a single mechanism uses two independently specified cells.
This covers the probability construction in Evidence Appendix G,
"Two copies of one variable". -/

namespace CtfLean.DuplicateResponseLaw

open WorldTerms FiniteExogenous KernelSemantics KernelFactorization FiniteProductLaw
open scoped BigOperators

universe v
variable {V : Type} [Fintype V] [DecidableEq V] {Value : V → Type v} {graph : Graph V}
variable [∀ x, Fintype (ResponseTable Value graph x)]

abbrev Corners (Value : V → Type v) (graph : Graph V) :=
  Bool → Bool → ResponseState Value graph

/-- At each row of the differing mechanism, its value uses only one bit.
All other mechanisms have a common table. -/
def SingleCellDependence (corners : Corners Value graph) (changed : V) : Prop :=
  (∀ x, x ≠ changed → ∀ a b, corners a b x = corners false false x) ∧
    ∀ inputs : ParentValues Value graph changed,
      (∀ a b, corners a b changed inputs = corners false b changed inputs) ∨
      (∀ a b, corners a b changed inputs = corners a false changed inputs)

private def pairedBit (opposed bit : Bool) : Bool :=
  if opposed then !bit else bit

private noncomputable def dirac {A : Type*} (point : A) (value : A) : ℝ := by
  classical
  exact if value = point then 1 else 0

private theorem dirac_nonnegative {A : Type*} (point value : A) : 0 ≤ dirac point value := by
  classical
  unfold dirac
  split <;> norm_num

private noncomputable def eventIndicator (p : Prop) : ℝ := by
  classical
  exact if p then 1 else 0

private theorem finiteMass_average_dirac {A : Type*} [Fintype A] (first second : A) (event : A → Prop) :
    finiteMass (fun point => (dirac first point + dirac second point) / 2) event =
      (eventIndicator (event first) + eventIndicator (event second)) / 2 := by
  classical
  have sums (p : A) : (∑ a, if event a then dirac p a else 0) = eventIndicator (event p) := by
    rw [Finset.sum_eq_single p]
    · simp [dirac, eventIndicator]
    · intro a _ different
      simp [dirac, different]
    · simp
  have split (point : A) :
      (if event point then (dirac first point + dirac second point) / 2 else 0) =
        ((if event point then dirac first point else 0) +
          (if event point then dirac second point else 0)) / 2 := by
    by_cases hit : event point <;> simp [hit]
  unfold finiteMass
  calc
    _ = ∑ a, ((if event a then dirac first a else 0) +
        (if event a then dirac second a else 0)) / 2 :=
      Finset.sum_congr rfl (fun a _ => split a)
    _ = _ := by simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, sums]

private noncomputable def baseWeight (corners : Corners Value graph) (side : Bool)
    (x : V) (table : ResponseTable Value graph x) : ℝ :=
  (dirac (corners false (pairedBit side false) x) table +
    dirac (corners true (pairedBit side true) x) table) / 2

private noncomputable def smoothWeight (corners : Corners Value graph) (side : Bool) (e : ℝ)
    (x : V) (table : ResponseTable Value graph x) : ℝ :=
  (1 - e) * baseWeight corners side x table +
    e / Fintype.card (ResponseTable Value graph x)

omit [Fintype V] [DecidableEq V] [∀ x, Fintype (ResponseTable Value graph x)] in
private theorem baseWeight_nonnegative (corners : Corners Value graph) (side : Bool)
    (x : V) (table : ResponseTable Value graph x) : 0 ≤ baseWeight corners side x table := by
  unfold baseWeight
  exact div_nonneg (add_nonneg (dirac_nonnegative _ _) (dirac_nonnegative _ _)) (by norm_num)

omit [Fintype V] [DecidableEq V] in
private theorem smoothWeight_nonnegative (corners : Corners Value graph) (side : Bool)
    (e : ℝ) (low : 0 ≤ e) (high : e ≤ 1) (x : V) (table : ResponseTable Value graph x) :
    0 ≤ smoothWeight corners side e x table :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr high) (baseWeight_nonnegative corners side x table))
    (div_nonneg low (Nat.cast_nonneg _))

omit [Fintype V] [DecidableEq V] in
private theorem table_card_positive (corners : Corners Value graph) (x : V) :
    0 < (Fintype.card (ResponseTable Value graph x) : ℝ) :=
  Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨corners false false x⟩)

omit [Fintype V] [DecidableEq V] in
private theorem smoothWeight_positive (corners : Corners Value graph) (side : Bool)
    (e : ℝ) (low : 0 < e) (high : e ≤ 1) (x : V) (table : ResponseTable Value graph x) :
    0 < smoothWeight corners side e x table :=
  add_pos_of_nonneg_of_pos
    (mul_nonneg (sub_nonneg.mpr high) (baseWeight_nonnegative corners side x table))
    (div_pos low (table_card_positive corners x))

omit [Fintype V] [DecidableEq V] in
private theorem baseWeight_normalized (corners : Corners Value graph) (side : Bool) (x : V) :
    ∑ table, baseWeight corners side x table = 1 := by
  classical
  rw [← show finiteMass (baseWeight corners side x) (fun _ => True) =
    ∑ table, baseWeight corners side x table by simp only [finiteMass, ite_true]]
  unfold baseWeight
  rw [finiteMass_average_dirac]
  norm_num [eventIndicator]

omit [Fintype V] [DecidableEq V] in
private theorem smoothWeight_normalized (corners : Corners Value graph) (side : Bool) (e : ℝ) (x : V) :
    ∑ table, smoothWeight corners side e x table = 1 := by
  classical
  have hcard := table_card_positive corners x
  have cancels : (Fintype.card (ResponseTable Value graph x) : ℝ) *
      (e / Fintype.card (ResponseTable Value graph x)) = e := by field_simp
  simp only [smoothWeight, Finset.sum_add_distrib, ← Finset.mul_sum,
    baseWeight_normalized, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    cancels, sub_add_cancel]

private noncomputable def smoothLaw (corners : Corners Value graph) (side : Bool) (e : ℝ)
    (low : 0 ≤ e) (high : e ≤ 1) : FiniteLaw (ResponseState Value graph) ℝ :=
  ofProduct (smoothWeight corners side e) (smoothWeight_nonnegative corners side e low high)
    (smoothWeight_normalized corners side e)

private def localTables : LocalModel.{0,v,v,v} Value (ResponseState Value graph) graph where
  Local x := ResponseTable Value graph x
  project x tables := tables x
  mechanism _ table := table

private noncomputable def smoothModel (corners : Corners Value graph) (side : Bool) (e : ℝ)
    (low : 0 < e) (high : e ≤ 1) (bidirected : V → V → Prop) :
    RealWeights.PositiveModel.{v,v} Value graph bidirected where
  State := ResponseState Value graph
  mechanism := localTables
  law := smoothLaw corners side e low.le high
  independent := by
    intro left right separated
    change Independent (mass (smoothLaw corners side e low.le high))
      (restrictBlock left) (restrictBlock right)
    rw [smoothLaw, ofProduct_mass]
    exact product_independent_blocks _ (smoothWeight_normalized corners side e) left right separated.1
  positive := by
    classical
    intro row
    change mass (smoothLaw corners side e low.le high)
      (fun state => ∀ x, runHard (tableModel Value graph) state (fun _ => none) x = row x) > 0
    rw [smoothLaw, ofProduct_mass]
    let tables : ResponseState Value graph := fun x _ => row x
    apply finiteMass_pos_of_point _
      (fun state => Finset.prod_nonneg
        (fun x _ => smoothWeight_nonnegative corners side e low.le high x (state x))) _ tables
    · intro x
      rw [runHard]
      rfl
    · exact Finset.prod_pos (fun x _ => smoothWeight_positive corners side e low high x (tables x))

/-- The product law evaluates a cylinder as the product of its individual
coordinate masses. -/
private theorem finiteMass_product_cylinder (weight : (x : V) → ResponseTable Value graph x → ℝ)
    (events : (x : V) → ResponseTable Value graph x → Prop) :
    finiteMass (productWeight weight) (fun state => ∀ x, events x (state x)) =
      ∏ x, finiteMass (weight x) (events x) := by
  classical
  unfold finiteMass
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro tables _
  by_cases inside : ∀ x, events x (tables x)
  · rw [ite_eq_left inside]
    exact Finset.prod_congr rfl (fun x _ => (ite_eq_left (inside x)).symm)
  · have failure : ∃ x, ¬ events x (tables x) := by
      by_contra all
      exact inside (fun x => Classical.byContradiction fun h => all ⟨x, h⟩)
    obtain ⟨x, absent⟩ := failure
    rw [ite_eq_right (fun full => absent (full x))]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right absent)

omit [Fintype V] [DecidableEq V] in
private theorem finiteMass_base_cell (corners : Corners Value graph) (side : Bool)
    (x : V) (inputs : ParentValues Value graph x) (value : Value x) :
    finiteMass (baseWeight corners side x) (fun table => table inputs = value) =
      (eventIndicator (corners false (pairedBit side false) x inputs = value) +
        eventIndicator (corners true (pairedBit side true) x inputs = value)) / 2 :=
  finiteMass_average_dirac _ _ _

omit [Fintype V] [DecidableEq V] in
private theorem base_cell_agreement (corners : Corners Value graph) (changed : V)
    (depends : SingleCellDependence corners changed)
    (x : V) (inputs : ParentValues Value graph x) (value : Value x) :
    finiteMass (baseWeight corners false x) (fun table => table inputs = value) =
      finiteMass (baseWeight corners true x) (fun table => table inputs = value) := by
  classical
  rw [finiteMass_base_cell, finiteMass_base_cell]
  simp only [pairedBit, Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_false, ite_true]
  by_cases same : x = changed
  · subst x
    rcases depends.2 inputs with left | right
    · rw [left true true, left true false, add_comm]
    · rw [right false true, right true true]
  · simp only [depends.1 x same]

omit [Fintype V] [DecidableEq V] in
private theorem smooth_cell_agreement (corners : Corners Value graph) (changed : V)
    (depends : SingleCellDependence corners changed) (e : ℝ)
    (x : V) (inputs : ParentValues Value graph x) (value : Value x) :
    finiteMass (smoothWeight corners false e x) (fun table => table inputs = value) =
      finiteMass (smoothWeight corners true e x) (fun table => table inputs = value) := by
  classical
  have expand (side : Bool) :
      finiteMass (smoothWeight corners side e x) (fun table => table inputs = value) =
        (1 - e) * finiteMass (baseWeight corners side x) (fun table => table inputs = value) +
          finiteMass (fun _ => e / Fintype.card (ResponseTable Value graph x))
            (fun table : ResponseTable Value graph x => table inputs = value) := by
    unfold finiteMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro table _
    by_cases hit : table inputs = value <;> simp [smoothWeight, hit]
  rw [expand, expand, base_cell_agreement corners changed depends]

private theorem smooth_kernel (corners : Corners Value graph) (side : Bool)
    (e : ℝ) (low : 0 ≤ e) (high : e ≤ 1) (retained : V → Prop) (row : Valuation Value) :
    kernelMass (tableModel Value graph) (smoothLaw corners side e low high) retained row =
      ∏ x, finiteMass (smoothWeight corners side e x)
        (fun table => retained x → table (fun p _ => row p) = row x) := by
  classical
  change mass (smoothLaw corners side e low high) (fun state => ∀ x, retained x →
    runHard (tableModel Value graph) state (clampOutside retained row) x = row x) = _
  rw [smoothLaw, ofProduct_mass, ← finiteMass_product_cylinder]
  apply congrArg (finiteMass _)
  funext state
  exact propext (kernel_event_iff_parent_constraints (tableModel Value graph) state retained row)

private theorem smooth_kernels_agree (corners : Corners Value graph) (changed : V)
    (depends : SingleCellDependence corners changed) (e : ℝ) (low : 0 ≤ e) (high : e ≤ 1)
    (retained : V → Prop) (row : Valuation Value) :
    kernelMass (tableModel Value graph) (smoothLaw corners false e low high) retained row =
      kernelMass (tableModel Value graph) (smoothLaw corners true e low high) retained row := by
  classical
  rw [smooth_kernel, smooth_kernel]
  apply Finset.prod_congr rfl
  intro x _
  by_cases kept : retained x
  · simpa only [kept, true_implies] using smooth_cell_agreement corners changed depends e x
      (fun p _ => row p) (row x)
  · simp only [kept, false_implies, finiteMass, ite_true, smoothWeight_normalized]

omit [DecidableEq V] [∀ x, Fintype (ResponseTable Value graph x)] in
private theorem productWeight_dirac (point tables : ResponseState Value graph) :
    productWeight (fun x => dirac (point x)) tables = dirac point tables := by
  classical
  by_cases same : tables = point
  · subst tables
    simp [productWeight, dirac]
  · have mismatch : ∃ x, tables x ≠ point x := by
      by_contra all
      exact same (funext fun x => Classical.byContradiction fun h => all ⟨x, h⟩)
    obtain ⟨x, mismatch⟩ := mismatch
    simp only [dirac, ite_eq_right same]
    apply Finset.prod_eq_zero (Finset.mem_univ x)
    exact ite_eq_right mismatch

omit [∀ x, Fintype (ResponseTable Value graph x)] in
private theorem base_productWeight (corners : Corners Value graph) (changed : V)
    (depends : SingleCellDependence corners changed) (side : Bool) (tables : ResponseState Value graph) :
    productWeight (baseWeight corners side) tables =
      (dirac (corners false (pairedBit side false)) tables +
        dirac (corners true (pairedBit side true)) tables) / 2 := by
  classical
  let a := corners false (pairedBit side false)
  let b := corners true (pairedBit side true)
  have sameOff (x : V) (hx : x ≠ changed) : a x = b x :=
    (depends.1 x hx _ _).trans (depends.1 x hx _ _).symm
  change (∏ x, baseWeight corners side x (tables x)) = (dirac a tables + dirac b tables) / 2
  rw [← productWeight_dirac a, ← productWeight_dirac b]
  change (∏ x, baseWeight corners side x (tables x)) =
    ((∏ x, dirac (a x) (tables x)) + ∏ x, dirac (b x) (tables x)) / 2
  have singled (f : V → ℝ) :
      (∏ x, f x) = f changed * ∏ x ∈ Finset.univ.erase changed, f x :=
    (Finset.mul_prod_erase Finset.univ f (Finset.mem_univ changed)).symm
  rw [singled (fun x => baseWeight corners side x (tables x)),
    singled (fun x => dirac (a x) (tables x)), singled (fun x => dirac (b x) (tables x))]
  have otherBase :
      (∏ x ∈ Finset.univ.erase changed, baseWeight corners side x (tables x)) =
        ∏ x ∈ Finset.univ.erase changed, dirac (a x) (tables x) := by
    apply Finset.prod_congr rfl
    intro x hx
    change (dirac (a x) (tables x) + dirac (b x) (tables x)) / 2 = _
    rw [← sameOff x (Finset.mem_erase.mp hx).1]
    ring
  have otherB :
      (∏ x ∈ Finset.univ.erase changed, dirac (b x) (tables x)) =
        ∏ x ∈ Finset.univ.erase changed, dirac (a x) (tables x) := by
    apply Finset.prod_congr rfl
    intro x hx
    rw [sameOff x (Finset.mem_erase.mp hx).1]
  rw [otherBase, otherB]
  change ((dirac (a changed) (tables changed) + dirac (b changed) (tables changed)) / 2) * _ = _
  ring

private noncomputable def eventCurve (corners : Corners Value graph) (side : Bool)
    (event : ResponseState Value graph → Prop) (e : ℝ) : ℝ :=
  finiteMass (productWeight (smoothWeight corners side e)) event

private theorem eventCurve_zero (corners : Corners Value graph) (changed : V)
    (depends : SingleCellDependence corners changed) (side : Bool)
    (event : ResponseState Value graph → Prop) :
    eventCurve corners side event 0 =
      (eventIndicator (event (corners false (pairedBit side false))) +
        eventIndicator (event (corners true (pairedBit side true)))) / 2 := by
  have zeroWeight : smoothWeight corners side 0 = baseWeight corners side := by
    funext x table
    simp [smoothWeight]
  unfold eventCurve
  rw [zeroWeight, show productWeight (baseWeight corners side) =
    (fun tables =>
      (dirac (corners false (pairedBit side false)) tables +
        dirac (corners true (pairedBit side true)) tables) / 2) from
    funext (base_productWeight corners changed depends side)]
  exact finiteMass_average_dirac _ _ _

private theorem eventCurve_continuous (corners : Corners Value graph) (side : Bool)
    (event : ResponseState Value graph → Prop) :
    Continuous (eventCurve corners side event) := by
  classical
  unfold eventCurve finiteMass
  apply continuous_finsetSum _
  intro table _
  by_cases hit : event table
  · simp only [ite_eq_left hit, productWeight]
    apply continuous_finsetProd _
    intro x _
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.div_const _)
  · simpa only [ite_eq_right hit] using continuous_const

private theorem positive_corners_rate (corners : Corners Value graph) (changed : V)
    (depends : SingleCellDependence corners changed)
    (event : ResponseState Value graph → Prop)
    (accepts : event (corners false false))
    (rejectsBoth : ¬ event (corners true true))
    (rejectsFirst : ¬ event (corners true false))
    (rejectsSecond : ¬ event (corners false true)) :
    ∃ step : ℕ, eventCurve corners false event (RationalWitnessWeights.searchRate step : ℝ) ≠
      eventCurve corners true event (RationalWitnessWeights.searchRate step : ℝ) := by
  classical
  have distinctAtZero : eventCurve corners false event 0 ≠ eventCurve corners true event 0 := by
    rw [eventCurve_zero corners changed depends, eventCurve_zero corners changed depends]
    norm_num [pairedBit, eventIndicator, accepts, rejectsBoth, rejectsFirst, rejectsSecond]
  obtain ⟨start, differs⟩ := RationalWitnessWeights.searchRate_eventually_contrast
    (eventCurve corners false event) (eventCurve corners true event)
    (eventCurve_continuous corners false event) (eventCurve_continuous corners true event) distinctAtZero
  exact ⟨start, differs start le_rfl⟩

/-- Smooth the agreeing and opposing pair independently at each variable.
Every response table tuple then has positive mass. The resulting SCMs
agree on every hard kernel and preserve the accepting-corner contrast. -/
theorem positive_counterpair_of_corners (corners : Corners Value graph) (changed : V)
    (depends : SingleCellDependence corners changed) (bidirected : V → V → Prop)
    (event : ResponseState Value graph → Prop)
    (accepts : event (corners false false))
    (rejectsBoth : ¬ event (corners true true))
    (rejectsFirst : ¬ event (corners true false))
    (rejectsSecond : ¬ event (corners false true)) :
    ∃ first second : RealWeights.PositiveModel.{v,v} Value graph bidirected,
      (∀ retained row, kernelMass first.mechanism.toModel first.law retained row =
        kernelMass second.mechanism.toModel second.law retained row) ∧
      mass first.law (fun state => event (responseState first.mechanism.toModel state)) ≠
        mass second.law (fun state => event (responseState second.mechanism.toModel state)) := by
  obtain ⟨step, contrast⟩ :=
    positive_corners_rate corners changed depends event accepts rejectsBoth rejectsFirst rejectsSecond
  let e : ℝ := RationalWitnessWeights.searchRate step
  have low : 0 < e := RationalWitnessWeights.searchRate_pos step
  have high : e ≤ 1 := RationalWitnessWeights.searchRate_le_one step
  refine ⟨smoothModel corners false e low high bidirected,
    smoothModel corners true e low high bidirected, ?_, ?_⟩
  · exact smooth_kernels_agree corners changed depends e low.le high
  · change mass (smoothLaw corners false e low.le high) event ≠
      mass (smoothLaw corners true e low.le high) event
    simp only [smoothLaw, ofProduct_mass]
    exact contrast

#print axioms positive_counterpair_of_corners

section CliqueRoots

open CliqueRootRecording
variable {SmallValue : V → Type} [∀ x, Fintype (ResponseTable SmallValue graph x)]

private noncomputable def smoothPresentation (corners : Corners SmallValue graph) (side : Bool) (e : ℝ)
    (low : 0 < e) (high : e ≤ 1) (bidirected : V → V → Prop) :
    Presentation (smoothModel corners side e low high bidirected) where
  Root := V
  RootValue := ResponseTable SmallValue graph
  rootFinite := inferInstance
  rootDecidableEq := inferInstance
  rootValueFinite _ := inferInstance
  scope owner x := owner = x
  clique _ _ _ different atX atY := (different (atX.symm.trans atY)).elim
  weight := smoothWeight corners side e
  nonnegative := smoothWeight_nonnegative corners side e low.le high
  normalized := smoothWeight_normalized corners side e
  encode := Equiv.refl _
  localResponse x localRoots := localRoots ⟨x, rfl⟩
  reads _ _ := rfl
  mass_eq event := congrFun (ofProduct_mass (smoothWeight corners side e)
    (smoothWeight_nonnegative corners side e low.le high) (smoothWeight_normalized corners side e)) event

/-- The two-copy counterexample agrees on every hard kernel and each of
its two models has one independent private root per vertex. -/
theorem positive_counterpair_of_corners_with_private_roots (corners : Corners SmallValue graph) (changed : V)
    (depends : SingleCellDependence corners changed) (bidirected : V → V → Prop)
    (event : ResponseState SmallValue graph → Prop)
    (accepts : event (corners false false))
    (rejectsBoth : ¬ event (corners true true))
    (rejectsFirst : ¬ event (corners true false))
    (rejectsSecond : ¬ event (corners false true)) :
    ∃ first second : RealWeights.PositiveModel.{0,0} SmallValue graph bidirected,
      Nonempty (Presentation first) ∧ Nonempty (Presentation second) ∧
      (∀ retained row, kernelMass first.mechanism.toModel first.law retained row =
        kernelMass second.mechanism.toModel second.law retained row) ∧
      mass first.law (fun state => event (responseState first.mechanism.toModel state)) ≠
        mass second.law (fun state => event (responseState second.mechanism.toModel state)) := by
  obtain ⟨step, contrast⟩ :=
    positive_corners_rate corners changed depends event accepts rejectsBoth rejectsFirst rejectsSecond
  let e : ℝ := RationalWitnessWeights.searchRate step
  have low : 0 < e := RationalWitnessWeights.searchRate_pos step
  have high : e ≤ 1 := RationalWitnessWeights.searchRate_le_one step
  refine ⟨smoothModel corners false e low high bidirected,
    smoothModel corners true e low high bidirected,
    ⟨smoothPresentation corners false e low high bidirected⟩,
    ⟨smoothPresentation corners true e low high bidirected⟩, ?_, ?_⟩
  · exact smooth_kernels_agree corners changed depends e low.le high
  · change mass (smoothLaw corners false e low.le high) event ≠
      mass (smoothLaw corners true e low.le high) event
    simp only [smoothLaw, ofProduct_mass]
    exact contrast

open RationalWitnessWeights

omit [Fintype V] [DecidableEq V] in
private theorem smoothWeight_isRational (corners : Corners SmallValue graph) (side : Bool)
    (q : ℚ) (x : V) (table : ResponseTable SmallValue graph x) :
    IsRational (smoothWeight corners side (q : ℝ) x table) := by
  classical
  have atomic (fixed response : ResponseTable SmallValue graph x) : IsRational (dirac fixed response) := by
    unfold dirac
    split
    · exact isRational_one
    · exact isRational_zero
  unfold smoothWeight baseWeight
  exact (((isRational_one.sub (isRational_rat q)).mul
    (((atomic _ _).add (atomic _ _)).div (isRational_nat 2))).add
      ((isRational_rat q).div (isRational_nat _)))

/-- The repeated-mechanism counterpair uses a positive rational rate
chosen along a prescribed sequence. Its actual private root marginals,
finite support weights, and every event mass are rational. -/
theorem positive_counterpair_of_corners_with_rational_private_roots
    (corners : Corners SmallValue graph) (changed : V)
    (depends : SingleCellDependence corners changed) (bidirected : V → V → Prop)
    (event : ResponseState SmallValue graph → Prop)
    (accepts : event (corners false false))
    (rejectsBoth : ¬ event (corners true true))
    (rejectsFirst : ¬ event (corners true false))
    (rejectsSecond : ¬ event (corners false true)) :
    ∃ first second : RealWeights.PositiveModel.{0,0} SmallValue graph bidirected,
      (∃ roots : Presentation first, ∀ r a, IsRational (roots.weight r a)) ∧
      (∃ roots : Presentation second, ∀ r a, IsRational (roots.weight r a)) ∧
      RationalRows first.law ∧ RationalRows second.law ∧
      (∀ retained row, kernelMass first.mechanism.toModel first.law retained row =
        kernelMass second.mechanism.toModel second.law retained row) ∧
      mass first.law (fun state => event (responseState first.mechanism.toModel state)) ≠
        mass second.law (fun state => event (responseState second.mechanism.toModel state)) := by
  obtain ⟨step, contrast⟩ :=
    positive_corners_rate corners changed depends event accepts rejectsBoth rejectsFirst rejectsSecond
  let q := searchRate step
  have low : 0 < (q : ℝ) := searchRate_pos step
  have high : (q : ℝ) ≤ 1 := searchRate_le_one step
  have rows (side : Bool) : RationalRows (smoothLaw corners side q low.le high) :=
    productLaw_rationalRows _ (smoothWeight_isRational corners side q) _ _
  refine ⟨smoothModel corners false q low high bidirected, smoothModel corners true q low high bidirected,
    ⟨smoothPresentation corners false q low high bidirected, smoothWeight_isRational corners false q⟩,
    ⟨smoothPresentation corners true q low high bidirected, smoothWeight_isRational corners true q⟩,
    rows false, rows true, smooth_kernels_agree corners changed depends q low.le high, ?_⟩
  change mass (smoothLaw corners false q low.le high) event ≠ mass (smoothLaw corners true q low.le high) event
  simp only [smoothLaw, ofProduct_mass]
  exact contrast

#print axioms positive_counterpair_of_corners_with_rational_private_roots

#print axioms positive_counterpair_of_corners_with_private_roots

end CliqueRoots

end CtfLean.DuplicateResponseLaw
