import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelSemantics

/-!
# Relabeling under a domain extension

Pointwise part of Evidence Appendix F's larger-domain construction. The
projection fixes each old value through its inclusion. A shared table chooses
one lift of each old value for each variable, independently of which world
or mechanism occurrence returns that value.
-/

namespace CtfLean.DomainExtension

open WorldTerms KernelSemantics

universe u v w e z

variable {Var : Type u} {Old : Var → Type v} {New : Var → Type w} {Exo : Type e}
variable {graph : Graph Var}

structure Extension (Old : Var → Type v) (New : Var → Type w) where
  project : (x : Var) → New x → Old x
  embed : (x : Var) → Old x → New x
  project_embed : ∀ x a, project x (embed x a) = a

structure Selection (extension : Extension Old New) where
  pick : (x : Var) → Old x → New x
  project_pick : ∀ x a, extension.project x (pick x a) = a

def decorateModel (extension : Extension Old New) (model : Model Old Exo graph) :
    Model New (Exo × Selection extension) graph where
  mechanism x state parents :=
    state.2.pick x (model.mechanism x state.1 (fun p edge => extension.project p (parents p edge)))

def projectHard (extension : Extension Old New) (hard : HardIntervention New) :
    HardIntervention Old :=
  fun x => (hard x).map (extension.project x)

/-- Every hard response projects to the response to the projected intervention,
including when the hard intervention uses a new value. -/
theorem runHard_projects (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) (hard : HardIntervention New) :
    ∀ x, extension.project x (runHard (decorateModel extension model) (state, choice) hard x) =
      runHard model state (projectHard extension hard) x := by
  intro x
  refine (InvImage.wf graph.rank Nat.lt_wfRel.wf).induction
    (C := fun y =>
      extension.project y (runHard (decorateModel extension model) (state, choice) hard y) =
        runHard model state (projectHard extension hard) y) x ?_
  intro x ih
  rw [runHard.eq_def (decorateModel extension model) (state, choice) hard x,
    runHard.eq_def model state (projectHard extension hard) x]
  cases h : hard x with
  | some a =>
    simp only [projectHard, h, Option.map_some]
  | none =>
    simp only [projectHard, h, Option.map_none, decorateModel, choice.project_pick]
    apply congrArg (model.mechanism x state)
    funext p edge
    exact ih p (graph.parentBefore edge)

def projectPlan {n : Nat} (extension : Extension Old New) (plan : WorldPlan New n) :
    WorldPlan Old n :=
  fun world x =>
    match plan world x with
    | .unassigned => .unassigned
    | .hard a => .hard (extension.project x a)
    | .natural earlier before => .natural earlier before

/-- Projection also commutes with ordered natural assignments to earlier
worlds, using the same relabeling choice throughout. -/
theorem runWorld_projects {n : Nat} (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) (plan : WorldPlan New n) :
    ∀ world x,
      extension.project x
        (runWorld (runHard (decorateModel extension model) (state, choice)) plan world x) =
      runWorld (runHard model state) (projectPlan extension plan) world x := by
  intro world
  refine (InvImage.wf Fin.val Nat.lt_wfRel.wf).induction
    (C := fun (e : Fin n) => ∀ x,
      extension.project x
        (runWorld (runHard (decorateModel extension model) (state, choice)) plan e x) =
      runWorld (runHard model state) (projectPlan extension plan) e x) world ?_
  intro world ih x
  rw [runWorld.eq_def (runHard (decorateModel extension model) (state, choice)) plan world,
    runWorld.eq_def (runHard model state) (projectPlan extension plan) world]
  rw [runHard_projects]
  congr 1
  funext y
  simp only [projectHard, resolveWorld, projectPlan]
  cases h : plan world y with
  | unassigned => rfl
  | hard a => rfl
  | natural previous earlier =>
    exact congrArg some (ih previous earlier y)

variable {Domain : Var → Type z}

/-- Rename the constants of a term while leaving its mechanism tree intact. -/
def mapTerm (rename : (x : Var) → Old x → Domain x) :
    {x : Var} → Term Old graph x → Term Domain graph x
  | _, .constant x a => .constant x (rename x a)
  | _, .mechanism x args => .mechanism x (fun p edge => mapTerm rename (args p edge))

/-- Projection commutes with the evaluation of every enlarged-domain term. -/
theorem eval_projects (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) {x : Var} (term : Term New graph x) :
    extension.project x (term.eval (decorateModel extension model) (state, choice)) =
      (mapTerm extension.project term).eval model state := by
  induction term with
  | constant => rfl
  | mechanism x _ ih =>
    simp only [mapTerm, Term.eval, decorateModel, choice.project_pick]
    apply congrArg (model.mechanism x state)
    funext p edge
    exact ih p edge

/-- Original named literals are included unchanged and evaluate to their
original values after projection. -/
theorem eval_included_projects (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) {x : Var} (term : Term Old graph x) :
    extension.project x ((mapTerm extension.embed term).eval
      (decorateModel extension model) (state, choice)) = term.eval model state := by
  induction term with
  | constant =>
    exact extension.project_embed _ _
  | mechanism x _ ih =>
    simp only [mapTerm, Term.eval, decorateModel, choice.project_pick]
    apply congrArg (model.mechanism x state)
    funext p edge
    exact ih p edge

def includeAtom (extension : Extension Old New) (atom : TermAtom Old graph) : TermAtom New graph :=
  ⟨atom.var, mapTerm extension.embed atom.term, extension.embed atom.var atom.value⟩

/-- A constant atom does not read the table. A mechanism atom uses the table
entry for its output variable and its required old value. -/
def requiredPair (atom : TermAtom Old graph) : Option ((x : Var) × Old x) :=
  match atom.term with
  | .constant _ _ => none
  | .mechanism _ _ => some ⟨atom.var, atom.value⟩

def Required (atoms : List (TermAtom Old graph)) (pair : (x : Var) × Old x) : Prop :=
  pair ∈ atoms.filterMap requiredPair

def KeepsName (extension : Extension Old New) (choice : Selection extension)
    (pair : (x : Var) × Old x) : Prop :=
  choice.pick pair.1 pair.2 = extension.embed pair.1 pair.2

private theorem included_atom_iff (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) (atom : TermAtom Old graph) :
    (includeAtom extension atom).term.eval (decorateModel extension model) (state, choice) =
        (includeAtom extension atom).value ↔
      atom.term.eval model state = atom.value ∧
        (∀ pair, requiredPair atom = some pair → KeepsName extension choice pair) := by
  obtain ⟨x, term, a⟩ := atom
  cases term with
  | constant x b =>
    constructor
    · intro h
      have projected := congrArg (extension.project x) h
      change extension.project x (extension.embed x b) =
        extension.project x (extension.embed x a) at projected
      simp only [extension.project_embed] at projected
      exact ⟨projected, fun _ noneEqualSome => by cases noneEqualSome⟩
    · intro h
      exact congrArg (extension.embed x) h.1
  | mechanism x args =>
    have picked : (mapTerm extension.embed (.mechanism x args)).eval
        (decorateModel extension model) (state, choice) =
        choice.pick x ((Term.mechanism x args).eval model state) := by
      simp only [mapTerm, Term.eval, decorateModel]
      apply congrArg (fun values => choice.pick x (model.mechanism x state values))
      funext p edge
      exact eval_included_projects extension model state choice (args p edge)
    change (mapTerm extension.embed (.mechanism x args)).eval
        (decorateModel extension model) (state, choice) = extension.embed x a ↔ _
    rw [picked]
    constructor
    · intro equals
      have oldEquals := congrArg (extension.project x) equals
      simp only [choice.project_pick, extension.project_embed] at oldEquals
      refine ⟨oldEquals, ?_⟩
      intro pair identifies
      change some ⟨x, a⟩ = some pair at identifies
      cases identifies
      simpa only [KeepsName, oldEquals] using equals
    · rintro ⟨oldEquals, kept⟩
      rw [oldEquals]
      exact kept ⟨x, a⟩ rfl

/-- The enlarged event is the original event and the selection of its
required named values. A pair is tested once by membership, even if many
atoms or worlds require the same pair. -/
theorem included_event_iff (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) (atoms : List (TermAtom Old graph)) :
    termEventHolds (decorateModel extension model) (state, choice)
        (atoms.map (includeAtom extension)) ↔
      termEventHolds model state atoms ∧
        (∀ pair, Required atoms pair → KeepsName extension choice pair) := by
  constructor
  · intro holds
    have atomHolds (atom : TermAtom Old graph) (mem : atom ∈ atoms) :=
      (included_atom_iff extension model state choice atom).mp
        (holds _ (List.mem_map.mpr ⟨atom, mem, rfl⟩))
    refine ⟨fun atom mem => (atomHolds atom mem).1, ?_⟩
    intro pair mem
    obtain ⟨atom, atomMem, identifies⟩ := List.mem_filterMap.mp mem
    exact (atomHolds atom atomMem).2 pair identifies
  · rintro ⟨oldHolds, keepsNames⟩ atom mem
    obtain ⟨source, sourceMem, rfl⟩ := List.mem_map.mp mem
    apply (included_atom_iff extension model state choice source).mpr
    exact ⟨oldHolds source sourceMem,
      fun pair identifies => keepsNames pair (List.mem_filterMap.mpr ⟨source, sourceMem, identifies⟩)⟩

/-- If a variable is not clamped, its new response is the lift chosen for
its projected original response. -/
theorem runHard_eq_pick_of_unfixed (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) (hard : HardIntervention New)
    (x : Var) (unfixed : hard x = none) :
    runHard (decorateModel extension model) (state, choice) hard x =
      choice.pick x (runHard model state (projectHard extension hard) x) := by
  rw [runHard.eq_def (decorateModel extension model) (state, choice) hard x,
    runHard.eq_def model state (projectHard extension hard) x]
  simp only [unfixed, projectHard, Option.map_none, decorateModel]
  apply congrArg (fun parents => choice.pick x (model.mechanism x state parents))
  funext p edge
  exact runHard_projects extension model state choice hard p

private theorem project_clampOutside (extension : Extension Old New)
    (retained : Var → Prop) [DecidablePred retained] (row : Valuation New) :
    projectHard extension (clampOutside retained row) =
      clampOutside retained (fun x => extension.project x (row x)) := by
  funext x
  by_cases h : retained x <;> simp [projectHard, clampOutside, h]

/-- Pointwise factorization of an ordinary kernel row on the larger domain. -/
theorem kernel_event_iff (extension : Extension Old New) (model : Model Old Exo graph)
    (state : Exo) (choice : Selection extension) (retained : Var → Prop)
    [DecidablePred retained] (row : Valuation New) :
    (∀ x, retained x →
      runHard (decorateModel extension model) (state, choice) (clampOutside retained row) x =
        row x) ↔
    (∀ x, retained x →
      runHard model state
        (clampOutside retained (fun y => extension.project y (row y))) x =
          extension.project x (row x)) ∧
    (∀ x, retained x → choice.pick x (extension.project x (row x)) = row x) := by
  have picked (x : Var) (kept : retained x) :
      runHard (decorateModel extension model) (state, choice) (clampOutside retained row) x =
      choice.pick x (runHard model state
        (clampOutside retained (fun y => extension.project y (row y))) x) := by
    rw [runHard_eq_pick_of_unfixed extension model state choice _ x
      (by simp [clampOutside, kept]), project_clampOutside]
  constructor
  · intro h
    have projected (x : Var) (kept : retained x) :
        runHard model state (clampOutside retained (fun y => extension.project y (row y))) x =
          extension.project x (row x) := by
      have e := congrArg (extension.project x) ((picked x kept).symm.trans (h x kept))
      simpa only [choice.project_pick] using e
    refine ⟨projected, ?_⟩
    intro x kept
    simpa only [projected x kept] using (picked x kept).symm.trans (h x kept)
  · rintro ⟨oldResponse, choiceCorrect⟩ x kept
    rw [picked x kept, oldResponse x kept]
    exact choiceCorrect x kept

section FiniteProbability

universe a b

variable {A : Type a} {B : Type b}

private def rectangle (first : A → Prop) (second : B → Prop) (p : A × B) : Prop :=
  first p.1 ∧ second p.2

private instance rectangleDecidable (first : A → Prop) (second : B → Prop)
    [DecidablePred first] [DecidablePred second] : DecidablePred (rectangle first second) :=
  fun x => inferInstanceAs (Decidable (first x.1 ∧ second x.2))

private def productRows (first : List (A × Rat)) (second : List (B × Rat)) :
    List ((A × B) × Rat) :=
  first.flatMap fun (x, weight) => second.map fun (y, otherWeight) =>
    ((x, y), weight * otherWeight)

private theorem rowMass_append {event : A → Prop} [DecidablePred event]
    (first second : List (A × Rat)) :
    rowMass event (first ++ second) = rowMass event first + rowMass event second := by
  induction first with
  | nil => simp [rowMass, Rat.zero_add]
  | cons entry _ ih =>
    obtain ⟨x, w⟩ := entry
    simp only [List.cons_append, rowMass, ih, Rat.add_assoc]

private theorem weighted_map_mass (first : A → Prop) (second : B → Prop)
    [DecidablePred first] [DecidablePred second] (x : A) (weight : Rat)
    (rows : List (B × Rat)) :
    rowMass (rectangle first second) (rows.map fun (y, w) => ((x, y), weight * w)) =
      (if first x then weight else 0) * rowMass second rows := by
  induction rows with
  | nil => simp [rowMass]
  | cons entry _ ih =>
    obtain ⟨y, otherWeight⟩ := entry
    by_cases hx : first x <;> by_cases hy : second y <;>
      simp [rowMass, rectangle, hx, hy, ih, Rat.mul_add]

private theorem product_rows_mass (first : A → Prop) (second : B → Prop)
    [DecidablePred first] [DecidablePred second]
    (left : List (A × Rat)) (right : List (B × Rat)) :
    rowMass (rectangle first second) (productRows left right) =
      rowMass first left * rowMass second right := by
  induction left with
  | nil => simp [productRows, rowMass]
  | cons entry rest ih =>
    obtain ⟨x, weight⟩ := entry
    change rowMass (rectangle first second)
        (right.map (fun (y, w) => ((x, y), weight * w)) ++ productRows rest right) =
      rowMass first ((x, weight) :: rest) * rowMass second right
    rw [rowMass_append, weighted_map_mass, ih]
    simp only [rowMass, Rat.add_mul]

private theorem rowMass_congr {first second : A → Prop} [DecidablePred first] [DecidablePred second]
    (same : ∀ x, first x ↔ second x) (rows : List (A × Rat)) :
    rowMass first rows = rowMass second rows := by
  induction rows with
  | nil => rfl
  | cons entry _ ih =>
    obtain ⟨x, w⟩ := entry
    by_cases h : first x
    · simp only [rowMass, h, (same x).mp h, ite_true, ih]
    · have other : ¬ second x := fun h' => h ((same x).mpr h')
      simp only [rowMass, h, other, ite_false, ih]

private theorem productRows_nonnegative (first : FiniteLaw A) (second : FiniteLaw B) :
    ∀ entry ∈ productRows first.rows second.rows, 0 ≤ entry.2 := by
  intro entry mem
  obtain ⟨⟨x, w⟩, leftMem, rowMem⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨y, q⟩, rightMem, rfl⟩ := List.mem_map.mp rowMem
  exact Rat.mul_nonneg (first.nonnegative (x, w) leftMem) (second.nonnegative (y, q) rightMem)

/-- Independent finite selection of an original state and a decoration table. -/
def productLaw (first : FiniteLaw A) (second : FiniteLaw B) : FiniteLaw (A × B) where
  rows := productRows first.rows second.rows
  nonnegative := productRows_nonnegative first second
  normalized := by
    have mass := product_rows_mass (fun _ => True) (fun _ => True) first.rows second.rows
    rw [first.normalized, second.normalized, Rat.one_mul] at mass
    have same : ∀ pair : A × B, True ↔ rectangle (fun _ => True) (fun _ => True) pair := by
      intro pair
      simp [rectangle]
    exact (rowMass_congr same _).trans mass

noncomputable def probability (law : FiniteLaw A) (event : A → Prop) : Rat := by
  classical
  exact eventMass law event

theorem productLaw_event (first : FiniteLaw A) (second : FiniteLaw B)
    (left : A → Prop) (right : B → Prop) :
    probability (productLaw first second) (rectangle left right) =
      probability first left * probability second right := by
  classical
  have step := product_rows_mass left right first.rows second.rows
  unfold probability eventMass
  exact (@rowMass_congr (A × B) (rectangle left right) (rectangle left right)
    (fun x => Classical.propDecidable (rectangle left right x)) (rectangleDecidable left right) (fun _ => Iff.rfl) _).trans step

private theorem probability_congr (law : FiniteLaw A) (left right : A → Prop)
    (same : ∀ x, left x ↔ right x) : probability law left = probability law right := by
  classical
  exact eventMass_eq_of_equivalence law left right same

/-- The event on the larger domain gains precisely the probability of
satisfying its required table entries under the independent table law. -/
theorem included_event_mass (extension : Extension Old New) (model : Model Old Exo graph)
    (initial : FiniteLaw Exo) (tables : FiniteLaw (Selection extension))
    (atoms : List (TermAtom Old graph)) :
    probability (productLaw initial tables) (fun pair =>
        termEventHolds (decorateModel extension model) pair (atoms.map (includeAtom extension))) =
      probability initial (fun state => termEventHolds model state atoms) *
        probability tables (fun choice => ∀ pair, Required atoms pair →
          KeepsName extension choice pair) := by
  rw [← productLaw_event]
  apply probability_congr
  intro ⟨state, choice⟩
  exact included_event_iff extension model state choice atoms

/-- The ordinary kernel on the larger domain scales by the table event for
the retained variables. The factor is independent of the original law. -/
theorem included_kernel_mass (extension : Extension Old New)
    (model : Model Old Exo graph) (initial : FiniteLaw Exo)
    (tables : FiniteLaw (Selection extension)) (retained : Var → Prop)
    (row : Valuation New) :
    kernelMass (decorateModel extension model) (productLaw initial tables) retained row =
      kernelMass model initial retained (fun x => extension.project x (row x)) *
        probability tables (fun choice => ∀ x, retained x →
          choice.pick x (extension.project x (row x)) = row x) := by
  classical
  change probability (productLaw initial tables)
      (fun pair => ∀ x, retained x →
        runHard (decorateModel extension model) pair (clampOutside retained row) x = row x) =
    probability initial (fun state => ∀ x, retained x →
      runHard model state (clampOutside retained (fun y => extension.project y (row y))) x =
        extension.project x (row x)) * _
  rw [← productLaw_event]
  apply probability_congr
  intro ⟨state, choice⟩
  exact kernel_event_iff extension model state choice retained row

def FullSupport (law : FiniteLaw A) : Prop :=
  ∀ point, 0 < probability law (fun sample => sample = point)

private theorem positive_of_mem (law : FiniteLaw A) (full : FullSupport law)
    (event : A → Prop) (sample : A) (h : event sample) : 0 < probability law event := by
  classical
  have bound : probability law (fun other => other = sample) ≤ probability law event :=
    eventMass_le_of_implication law _ _ (fun _ equal => equal ▸ h)
  exact Rat.not_le.mp fun nonpositive => Rat.not_le.mpr (full sample)
    (Rat.le_trans bound nonpositive)

def namedSelection (extension : Extension Old New) : Selection extension where
  pick := extension.embed
  project_pick := extension.project_embed

/-- A table with full support on selections gives each named-value constraint
event positive probability. The inclusion itself is a valid table. -/
theorem named_factor_positive (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) (full : FullSupport tables)
    (atoms : List (TermAtom Old graph)) :
    0 < probability tables (fun choice => ∀ pair, Required atoms pair →
      KeepsName extension choice pair) :=
  positive_of_mem tables full _ (namedSelection extension) (fun _ _ => rfl)

noncomputable def rowSelection (extension : Extension Old New) (row : Valuation New) :
    Selection extension := by
  classical
  refine { pick := fun x a => if extension.project x (row x) = a
      then row x else extension.embed x a, project_pick := ?_ }
  intro x a
  by_cases seen : extension.project x (row x) = a
  · simp [seen]
  · simp [seen, extension.project_embed]

theorem kernel_factor_positive (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) (full : FullSupport tables)
    (retained : Var → Prop) (row : Valuation New) :
    0 < probability tables (fun choice => ∀ x, retained x →
      choice.pick x (extension.project x (row x)) = row x) := by
  refine positive_of_mem tables full _ (rowSelection extension row) ?_
  intro x _
  simp [rowSelection]

/-- A common relabeling law preserves agreement on all values of each
available interventional kernel, including the new values. -/
theorem included_kernel_eq_of_eq (extension : Extension Old New)
    (left right : Model Old Exo graph) (leftLaw rightLaw : FiniteLaw Exo)
    (tables : FiniteLaw (Selection extension)) (retained : Var → Prop)
    (agrees : ∀ row, kernelMass left leftLaw retained row =
      kernelMass right rightLaw retained row) (row : Valuation New) :
    kernelMass (decorateModel extension left) (productLaw leftLaw tables) retained row =
      kernelMass (decorateModel extension right) (productLaw rightLaw tables) retained row := by
  rw [included_kernel_mass, included_kernel_mass, agrees]

theorem included_kernel_positive (extension : Extension Old New)
    (model : Model Old Exo graph) (initial : FiniteLaw Exo)
    (tables : FiniteLaw (Selection extension)) (full : FullSupport tables)
    (retained : Var → Prop) (row : Valuation New)
    (positive : 0 < kernelMass model initial retained (fun x => extension.project x (row x))) :
    0 < kernelMass (decorateModel extension model) (productLaw initial tables) retained row := by
  rw [included_kernel_mass]
  exact Rat.mul_pos positive (kernel_factor_positive extension tables full retained row)

private theorem unequal_after_scale (left right factor : Rat) (distinct : left ≠ right)
    (nonzero : factor ≠ 0) : left * factor ≠ right * factor := by
  intro equal
  have recovered := congrArg (fun value : Rat => value * factor⁻¹) equal
  simp only [Rat.mul_assoc, Rat.mul_inv_cancel factor nonzero, Rat.mul_one] at recovered
  exact distinct recovered

/-- A nonzero unconditional contrast persists with the common table law. -/
theorem included_event_ne_of_ne (extension : Extension Old New)
    (left right : Model Old Exo graph) (leftLaw rightLaw : FiniteLaw Exo)
    (tables : FiniteLaw (Selection extension)) (full : FullSupport tables)
    (atoms : List (TermAtom Old graph)) (distinct :
      probability leftLaw (fun state => termEventHolds left state atoms) ≠
      probability rightLaw (fun state => termEventHolds right state atoms)) :
    probability (productLaw leftLaw tables) (fun pair =>
        termEventHolds (decorateModel extension left) pair (atoms.map (includeAtom extension))) ≠
      probability (productLaw rightLaw tables) (fun pair =>
        termEventHolds (decorateModel extension right) pair (atoms.map (includeAtom extension))) := by
  rw [included_event_mass, included_event_mass]
  exact unequal_after_scale _ _ _ distinct (Rat.ne_of_gt (named_factor_positive extension tables full atoms))

noncomputable def eventProbability (model : Model Old Exo graph) (law : FiniteLaw Exo)
    (atoms : List (TermAtom Old graph)) : Rat :=
  probability law (fun state => termEventHolds model state atoms)

noncomputable def conditionalProbability (model : Model Old Exo graph) (law : FiniteLaw Exo)
    (outcome evidence : List (TermAtom Old graph)) : Rat :=
  eventProbability model law (outcome ++ evidence) / eventProbability model law evidence

noncomputable def nameFactor (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) (atoms : List (TermAtom Old graph)) : Rat :=
  probability tables (fun choice => ∀ pair, Required atoms pair → KeepsName extension choice pair)

private theorem div_mul_div (x y a b : Rat) : (x * a) / (y * b) = (x / y) * (a / b) := by
  simp only [Rat.div_def, Rat.inv_mul_rev]
  rw [Rat.mul_assoc x a, Rat.mul_assoc x y⁻¹, Rat.mul_comm b⁻¹ y⁻¹,
    ← Rat.mul_assoc a y⁻¹, Rat.mul_comm a y⁻¹, Rat.mul_assoc y⁻¹ a]

/-- The conditional probability scales by the ratio of the two common factors. -/
theorem included_conditional_eq (extension : Extension Old New)
    (model : Model Old Exo graph) (initial : FiniteLaw Exo)
    (tables : FiniteLaw (Selection extension)) (outcome evidence : List (TermAtom Old graph)) :
    conditionalProbability (decorateModel extension model) (productLaw initial tables)
      (outcome.map (includeAtom extension)) (evidence.map (includeAtom extension)) =
    conditionalProbability model initial outcome evidence *
      (nameFactor extension tables (outcome ++ evidence) / nameFactor extension tables evidence) := by
  unfold conditionalProbability eventProbability nameFactor
  rw [← List.map_append, included_event_mass, included_event_mass]
  exact div_mul_div _ _ _ _

/-- Conditioning stays defined whenever it was originally defined. -/
theorem included_evidence_positive (extension : Extension Old New)
    (model : Model Old Exo graph) (initial : FiniteLaw Exo)
    (tables : FiniteLaw (Selection extension)) (full : FullSupport tables)
    (evidence : List (TermAtom Old graph)) (positive : 0 < eventProbability model initial evidence) :
    0 < eventProbability (decorateModel extension model) (productLaw initial tables)
      (evidence.map (includeAtom extension)) := by
  unfold eventProbability
  rw [included_event_mass]
  exact Rat.mul_pos positive (named_factor_positive extension tables full evidence)

theorem positive_conditional_factor (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) (full : FullSupport tables)
    (outcome evidence : List (TermAtom Old graph)) :
    0 < nameFactor extension tables (outcome ++ evidence) / nameFactor extension tables evidence := by
  rw [Rat.div_def]
  exact Rat.mul_pos (named_factor_positive extension tables full (outcome ++ evidence))
    (Rat.inv_pos.mpr (named_factor_positive extension tables full evidence))

/-- The positive-evidence branch preserves the conditional contrast as well
as positivity of both evidence probabilities. -/
theorem included_conditional_ne_of_ne (extension : Extension Old New)
    (left right : Model Old Exo graph) (leftLaw rightLaw : FiniteLaw Exo)
    (tables : FiniteLaw (Selection extension)) (full : FullSupport tables)
    (outcome evidence : List (TermAtom Old graph))
    (leftPositive : 0 < eventProbability left leftLaw evidence)
    (rightPositive : 0 < eventProbability right rightLaw evidence)
    (distinct : conditionalProbability left leftLaw outcome evidence ≠
      conditionalProbability right rightLaw outcome evidence) :
    (0 < eventProbability (decorateModel extension left) (productLaw leftLaw tables)
      (evidence.map (includeAtom extension))) ∧
    (0 < eventProbability (decorateModel extension right) (productLaw rightLaw tables)
      (evidence.map (includeAtom extension))) ∧
    conditionalProbability (decorateModel extension left) (productLaw leftLaw tables)
      (outcome.map (includeAtom extension)) (evidence.map (includeAtom extension)) ≠
    conditionalProbability (decorateModel extension right) (productLaw rightLaw tables)
      (outcome.map (includeAtom extension)) (evidence.map (includeAtom extension)) := by
  refine ⟨included_evidence_positive extension left leftLaw tables full evidence leftPositive,
    included_evidence_positive extension right rightLaw tables full evidence rightPositive, ?_⟩
  rw [included_conditional_eq, included_conditional_eq]
  exact unequal_after_scale _ _ _ distinct (Rat.ne_of_gt
    (positive_conditional_factor extension tables full outcome evidence))

abbrev TableCell (Value : Var → Type v) := (x : Var) × Value x

def cellOf (extension : Extension Old New) (target : TableCell New) : TableCell Old :=
  ⟨target.1, extension.project target.1 target.2⟩

def cellMatches (extension : Extension Old New) (choice : Selection extension)
    (target : TableCell New) : Prop :=
  choice.pick target.1 (extension.project target.1 target.2) = target.2

/-- The requested entry marginals are positive, and events reading distinct
old cells have product probabilities. -/
structure IndependentEntries (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) where
  weight : TableCell New → Rat
  positive : ∀ target, 0 < weight target
  joint : ∀ targets : List (TableCell New), (targets.map (cellOf extension)).Nodup →
    probability tables (fun choice => ∀ target ∈ targets, cellMatches extension choice target) =
      (targets.map weight).prod

private def namedTarget (extension : Extension Old New) (cell : TableCell Old) : TableCell New :=
  ⟨cell.1, extension.embed cell.1 cell.2⟩

/-- Equation (lift-event): the event scales by the product of selector
probabilities, counted once per distinct output pair. -/
theorem nameFactor_eq_product (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) (independent : IndependentEntries extension tables)
    (atoms : List (TermAtom Old graph)) (cells : List (TableCell Old)) (unique : cells.Nodup)
    (covers : ∀ cell, Required atoms cell ↔ cell ∈ cells) :
    nameFactor extension tables atoms = (cells.map (fun cell => independent.weight
      (namedTarget extension cell))).prod := by
  have preserves : (cells.map (namedTarget extension)).map (cellOf extension) = cells := by
    clear unique covers
    induction cells with
    | nil => rfl
    | cons cell rest ih =>
      obtain ⟨x, a⟩ := cell
      simp only [List.map_cons, namedTarget, cellOf, extension.project_embed, ih]
  have product := independent.joint (cells.map (namedTarget extension))
    (preserves.symm ▸ unique)
  simp only [List.map_map, Function.comp_def] at product
  rw [← product]
  apply probability_congr
  intro choice
  constructor
  · intro h target mem
    obtain ⟨cell, cellMem, rfl⟩ := List.mem_map.mp mem
    simpa only [cellMatches, namedTarget, extension.project_embed, KeepsName] using
      h cell ((covers cell).mpr cellMem)
  · intro h cell required
    have selected := h _ (List.mem_map.mpr ⟨cell, (covers cell).mp required, rfl⟩)
    simpa only [cellMatches, namedTarget, extension.project_embed, KeepsName] using selected

/-- Equation (lift-kernel): a kernel uses one selector cell per retained
variable, including when the target values are newly added. -/
theorem kernelFactor_eq_product (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) (independent : IndependentEntries extension tables)
    (retained : Var → Prop) (row : Valuation New) (variables : List Var) (unique : variables.Nodup)
    (covers : ∀ x, retained x ↔ x ∈ variables) :
    probability tables (fun choice => ∀ x, retained x →
      choice.pick x (extension.project x (row x)) = row x) =
      (variables.map (fun x => independent.weight ⟨x, row x⟩)).prod := by
  let targets := variables.map (fun x => (⟨x, row x⟩ : TableCell New))
  have projectedUnique : (targets.map (cellOf extension)).Nodup := by
    dsimp only [targets]
    rw [List.map_map]
    exact unique.map _ (fun x y different same => different (congrArg Sigma.fst same))
  have product := independent.joint targets projectedUnique
  unfold targets at product
  simp only [List.map_map, Function.comp_def] at product
  rw [← product]
  apply probability_congr
  intro choice
  constructor
  · intro h target mem
    obtain ⟨x, inVars, rfl⟩ := List.mem_map.mp mem
    exact h x ((covers x).mpr inVars)
  · intro h x keep
    exact h ⟨x, row x⟩ (List.mem_map.mpr ⟨x, (covers x).mp keep, rfl⟩)

private theorem product_positive {T : Type a} (entries : List T) (weight : T → Rat)
    (positive : ∀ entry, 0 < weight entry) : 0 < (entries.map weight).prod := by
  induction entries with
  | nil =>
    change (0 : Rat) < 1
    decide
  | cons head _ ih => exact Rat.mul_pos (positive head) ih

/-- When all old cells have a finite enumeration, positive independent
entry weights imply every complete table has positive mass. -/
theorem independent_entries_full_support (extension : Extension Old New)
    (tables : FiniteLaw (Selection extension)) (independent : IndependentEntries extension tables)
    (cells : List (TableCell Old)) (unique : cells.Nodup) (covers : ∀ cell, cell ∈ cells) :
    FullSupport tables := by
  intro table
  let toTarget (cell : TableCell Old) : TableCell New :=
    ⟨cell.1, table.pick cell.1 cell.2⟩
  let targets := cells.map toTarget
  have sameCells : targets.map (cellOf extension) = cells := by
    change (cells.map toTarget).map (cellOf extension) = cells
    clear unique covers
    induction cells with
    | nil => rfl
    | cons cell rest ih =>
      obtain ⟨x, a⟩ := cell
      simp only [List.map_cons, toTarget, cellOf, table.project_pick, ih]
  have sameEvents (sample : Selection extension) :
      sample = table ↔ ∀ target ∈ targets, cellMatches extension sample target := by
    constructor
    · rintro rfl target mem
      obtain ⟨⟨x, a⟩, _, rfl⟩ := List.mem_map.mp mem
      simp only [cellMatches, toTarget, sample.project_pick]
    · intro satisfies
      have pickEq : sample.pick = table.pick := by
        funext x a
        have selects := satisfies (toTarget ⟨x, a⟩)
          (List.mem_map.mpr ⟨⟨x, a⟩, covers ⟨x, a⟩, rfl⟩)
        simpa only [cellMatches, toTarget, table.project_pick] using selects
      cases sample
      cases table
      cases pickEq
      rfl
  rw [probability_congr tables _ _ sameEvents, independent.joint targets (sameCells.symm ▸ unique)]
  exact product_positive targets independent.weight independent.positive

end FiniteProbability

#print axioms runHard_projects
#print axioms runWorld_projects
#print axioms eval_projects
#print axioms included_event_iff
#print axioms included_event_mass
#print axioms included_kernel_mass
#print axioms included_kernel_eq_of_eq
#print axioms included_kernel_positive
#print axioms included_event_ne_of_ne
#print axioms included_conditional_ne_of_ne
#print axioms nameFactor_eq_product
#print axioms kernelFactor_eq_product
#print axioms independent_entries_full_support

end CtfLean.DomainExtension
