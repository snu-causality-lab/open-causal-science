import Std

/-!
Edge-scoped fair signs in the response-table open realization. The construction
needs connectedness of each block. Acyclicity of the chosen spanning subgraph
is not needed for the sign expectation.
-/

namespace CtfLean.EdgeSignMoments

universe u v

private def parityOn (xs : List α) (bit : α → Bool) : Bool :=
  match xs with
  | [] => false
  | x :: rest => bit x ^^ parityOn rest bit

private def productOn (xs : List α) (factor : α → Rat) : Rat :=
  match xs with
  | [] => 1
  | x :: rest => factor x * productOn rest factor

private def sign (bit : Bool) : Rat := if bit then -1 else 1

private theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> decide +kernel

private theorem parity_product (xs : List α) (f : α → Bool) :
    sign (parityOn xs f) = productOn xs (fun x => sign (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [parityOn, productOn, sign_xor, ih]

private theorem xor_interleave (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem parity_xor (xs : List α) (f g : α → Bool) :
    parityOn xs (fun x => f x ^^ g x) = (parityOn xs f ^^ parityOn xs g) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [parityOn, ih, xor_interleave]

private theorem parity_and (xs : List α) (f : α → Bool) (b : Bool) :
    parityOn xs (fun x => f x && b) = (parityOn xs f && b) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [parityOn, ih, Bool.and_xor_distrib_right]

private theorem parity_map (xs : List α) (f : α → β) (g : β → Bool) :
    parityOn (xs.map f) g = parityOn xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, parityOn, ih]

private theorem product_map (xs : List α) (f : α → β) (g : β → Rat) :
    productOn (xs.map f) g = productOn xs (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [List.map_cons, productOn, ih]

private theorem parity_zero (xs : List α) : parityOn xs (fun _ => false) = false := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [parityOn, ih, Bool.xor_false]

private theorem parity_exchange (xs : List α) (ys : List β) (f : α → β → Bool) :
    parityOn xs (fun x => parityOn ys (f x)) =
    parityOn ys (fun y => parityOn xs (fun x => f x y)) := by
  induction xs with
  | nil => exact (parity_zero ys).symm
  | cons x rest ih =>
    simp only [parityOn, parity_xor, ih]

/-- Expectation in the product of the fair sign laws, integrating in index order. -/
def fairMean : {n : Nat} → ((Fin n → Bool) → Rat) → Rat
  | 0, f => f Fin.elim0
  | n + 1, f =>
    (1/2) * (fairMean (n := n) (fun tail => f (Fin.cases false tail)) +
      fairMean (n := n) (fun tail => f (Fin.cases true tail)))

private theorem fairMean_scale (n : Nat) (factor : Rat) (f : (Fin n → Bool) → Rat) :
    fairMean (fun bits => factor * f bits) = factor * fairMean f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fairMean, ih, ← Rat.mul_add, ← Rat.mul_assoc]
    rw [Rat.mul_comm (1/2 : Rat) factor]

private theorem fairMean_product (n : Nat) (f : Fin n → Bool → Rat) :
    fairMean (fun bits => productOn (List.finRange n) (fun i => f i (bits i))) =
      productOn (List.finRange n) (fun i => (1/2) * (f i false + f i true)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [fairMean, List.finRange_succ, productOn, product_map,
      Fin.cases_zero, Fin.cases_succ, fairMean_scale, ih]
    rw [← Rat.add_mul, Rat.mul_assoc]

private theorem product_indicator_zero (xs : List α) (mask : α → Bool) :
    productOn xs (fun x => if mask x then 0 else 1) =
      if ∃ x ∈ xs, mask x = true then 0 else 1 := by
  classical
  induction xs with
  | nil => simp [productOn]
  | cons x rest ih =>
    cases h : mask x <;>
      simp [productOn, ih, List.mem_cons, h, or_and_right, exists_or]

/-- Each sign used with odd multiplicity contributes a zero mean. -/
theorem fairMean_masked_parity {n : Nat} (mask : Fin n → Bool) :
    fairMean (fun bits => sign (parityOn (List.finRange n) (fun i => mask i && bits i))) =
      if ∃ i, mask i = true then 0 else 1 := by
  classical
  simp only [parity_product]
  rw [fairMean_product n (fun i b => sign (mask i && b))]
  have coordinateMean (i : Fin n) :
      (1/2 : Rat) * (sign (mask i && false) + sign (mask i && true)) =
        if mask i then 0 else 1 := by
    cases mask i <;> decide +kernel
  simp only [coordinateMean]
  have allBounds (i : Fin n) : i ∈ List.finRange n := List.mem_finRange i
  simpa [allBounds] using product_indicator_zero (List.finRange n) mask

variable {Vertex : Type u} [DecidableEq Vertex] {edgeCount : Nat}

abbrev Edges (Vertex : Type u) (edgeCount : Nat) := Fin edgeCount → Vertex × Vertex
abbrev Signs (edgeCount : Nat) := Fin edgeCount → Bool

private def incidentParity (ends : Vertex × Vertex) (v : Vertex) : Bool :=
  decide (v = ends.1) ^^ decide (v = ends.2)

/-- A vertex uses precisely the signs of its incident edges when endpoints are distinct. -/
def vertexSign (edges : Edges Vertex edgeCount) (v : Vertex) (bits : Signs edgeCount) : Rat :=
  sign (parityOn (List.finRange edgeCount) (fun e => incidentParity (edges e) v && bits e))

theorem vertex_sign_values (edges : Edges Vertex edgeCount) (v : Vertex) (bits : Signs edgeCount) :
    vertexSign edges v bits = -1 ∨ vertexSign edges v bits = 1 := by
  unfold vertexSign sign
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem vertex_sign_depends_on_incident_edges (edges : Edges Vertex edgeCount) (v : Vertex)
    (left right : Signs edgeCount)
    (agrees : ∀ e, v = (edges e).1 ∨ v = (edges e).2 → left e = right e) :
    vertexSign edges v left = vertexSign edges v right := by
  unfold vertexSign
  apply congrArg sign
  apply congrArg (parityOn (List.finRange edgeCount))
  funext e
  by_cases incident : v = (edges e).1 ∨ v = (edges e).2
  · rw [agrees e incident]
  · have notLeft : v ≠ (edges e).1 := fun equal => incident (Or.inl equal)
    have notRight : v ≠ (edges e).2 := fun equal => incident (Or.inr equal)
    simp [incidentParity, notLeft, notRight]

def selectedProduct (edges : Edges Vertex edgeCount) (selected : List Vertex)
    (bits : Signs edgeCount) : Rat :=
  productOn selected (fun v => vertexSign edges v bits)

def crossing (ends : Vertex × Vertex) (selected : List Vertex) : Bool :=
  decide (ends.1 ∈ selected) ^^ decide (ends.2 ∈ selected)

private theorem parity_membership (selected : List Vertex) (unique : selected.Nodup) (target : Vertex) :
    parityOn selected (fun v => decide (v = target)) = decide (target ∈ selected) := by
  induction selected with
  | nil => rfl
  | cons v rest ih =>
    obtain ⟨fresh, uniqueRest⟩ := List.nodup_cons.mp unique
    simp only [parityOn, ih uniqueRest, List.mem_cons]
    by_cases h : v = target
    · subst target
      simp [fresh]
    · simp [h, Ne.symm h]

private theorem parity_incidence (ends : Vertex × Vertex) (selected : List Vertex)
    (unique : selected.Nodup) :
    parityOn selected (incidentParity ends) = crossing ends selected := by
  change parityOn selected (fun v => decide (v = ends.1) ^^ decide (v = ends.2)) =
    crossing ends selected
  simp only [crossing, parity_xor, parity_membership selected unique]

private theorem selected_parity_eq_crossing (edges : Edges Vertex edgeCount) (selected : List Vertex)
    (unique : selected.Nodup) (bits : Signs edgeCount) :
    parityOn selected (fun v =>
      parityOn (List.finRange edgeCount) (fun e => incidentParity (edges e) v && bits e)) =
    parityOn (List.finRange edgeCount) (fun e => crossing (edges e) selected && bits e) := by
  rw [parity_exchange]
  simp only [parity_and, parity_incidence _ selected unique]

theorem selected_product_eq_crossing (edges : Edges Vertex edgeCount) (selected : List Vertex)
    (unique : selected.Nodup) (bits : Signs edgeCount) :
    selectedProduct edges selected bits =
      sign (parityOn (List.finRange edgeCount) (fun e => crossing (edges e) selected && bits e)) := by
  unfold selectedProduct vertexSign
  rw [← parity_product, selected_parity_eq_crossing edges selected unique bits]

theorem selected_mean (edges : Edges Vertex edgeCount) (selected : List Vertex)
    (unique : selected.Nodup) :
    fairMean (selectedProduct edges selected) =
      if ∃ e, crossing (edges e) selected = true then 0 else 1 := by
  classical
  simp only [← fairMean_masked_parity]
  apply congrArg fairMean
  funext bits
  exact selected_product_eq_crossing edges selected unique bits

/-- Undirected reachability using only the permitted edge indices. -/
inductive ReachableUsing (edges : Edges Vertex edgeCount) (permitted : Fin edgeCount → Prop)
    (start : Vertex) : Vertex → Prop
  | stay : ReachableUsing edges permitted start start
  | forward (e : Fin edgeCount) : permitted e →
    ReachableUsing edges permitted start (edges e).1 → ReachableUsing edges permitted start (edges e).2
  | backward (e : Fin edgeCount) : permitted e →
    ReachableUsing edges permitted start (edges e).2 → ReachableUsing edges permitted start (edges e).1

abbrev Reachable (edges : Edges Vertex edgeCount) :=
  ReachableUsing edges (fun _ => True)

private theorem membership_constant_on_paths (edges : Edges Vertex edgeCount)
    (selected : List Vertex) {permitted : Fin edgeCount → Prop}
    (noCrossing : ∀ e, permitted e → crossing (edges e) selected ≠ true)
    {start finish : Vertex} (path : ReachableUsing edges permitted start finish) :
    start ∈ selected ↔ finish ∈ selected := by
  have incidence (e : Fin edgeCount) (allowed : permitted e) :
      (edges e).1 ∈ selected ↔ (edges e).2 ∈ selected := by
    have noCut := noCrossing e allowed
    by_cases hLeft : (edges e).1 ∈ selected <;> by_cases hRight : (edges e).2 ∈ selected <;>
      simp_all [crossing]
  induction path with
  | stay => rfl
  | forward e allowed _ ih => exact ih.trans (incidence e allowed)
  | backward e allowed _ ih => exact ih.trans (incidence e allowed).symm

theorem proper_subset_mean_zero (edges : Edges Vertex edgeCount) (selected : List Vertex)
    (unique : selected.Nodup) {included omitted : Vertex}
    (inside : included ∈ selected) (outside : omitted ∉ selected)
    (path : Reachable edges included omitted) :
    fairMean (selectedProduct edges selected) = 0 := by
  classical
  rw [selected_mean edges selected unique]
  apply ite_eq_left
  by_cases someCrossing : ∃ e, crossing (edges e) selected = true
  · exact someCrossing
  exfalso
  have noCrossing (e : Fin edgeCount) : crossing (edges e) selected ≠ true :=
    fun crosses => someCrossing ⟨e, crosses⟩
  exact outside ((membership_constant_on_paths edges selected (fun e _ => noCrossing e) path).mp inside)

theorem full_block_mean_one (edges : Edges Vertex edgeCount) (block : List Vertex)
    (unique : block.Nodup) (allEndpoints : ∀ e, (edges e).1 ∈ block ∧ (edges e).2 ∈ block) :
    fairMean (selectedProduct edges block) = 1 := by
  classical
  rw [selected_mean edges block unique]
  apply ite_eq_right
  rintro ⟨e, crosses⟩
  simp [crossing, (allEndpoints e).1, (allEndpoints e).2] at crosses

section Selections

variable {Collection : Type v} [DecidableEq Collection]

private theorem parity_one_key (keys : List Collection) (unique : keys.Nodup)
    (key : Collection) (present : key ∈ keys) (value : Collection → Bool) (bit : Bool) :
    parityOn keys (fun k => value k && (decide (key = k) && bit)) = (value key && bit) := by
  have rewrite : (fun k => value k && (decide (key = k) && bit)) =
      (fun k => decide (k = key) && (value key && bit)) := by
    funext k
    by_cases eq : k = key
    · subst k
      simp
    · simp [eq, Ne.symm eq]
  rw [rewrite, parity_and, parity_membership keys unique]
  simp [present]

/-- Each root belongs to a single collection even when its endpoints recur in
different collections. The selected list records which variables chose each collection. -/
def collectionsProduct (edges : Edges Vertex edgeCount) (label : Fin edgeCount → Collection)
    (keys : List Collection) (selected : Collection → List Vertex) (bits : Signs edgeCount) : Rat :=
  productOn keys fun key =>
    selectedProduct edges (selected key) (fun e => decide (label e = key) && bits e)

theorem collections_mean (edges : Edges Vertex edgeCount) (label : Fin edgeCount → Collection)
    (keys : List Collection) (uniqueKeys : keys.Nodup) (listed : ∀ e, label e ∈ keys)
    (selected : Collection → List Vertex) (unique : ∀ key, (selected key).Nodup) :
    fairMean (collectionsProduct edges label keys selected) =
      if ∃ e, crossing (edges e) (selected (label e)) = true then 0 else 1 := by
  classical
  rw [← fairMean_masked_parity]
  apply congrArg fairMean
  funext bits
  unfold collectionsProduct
  simp only [selected_product_eq_crossing edges _ (unique _), ← parity_product]
  rw [parity_exchange]
  apply congrArg sign
  apply congrArg (parityOn (List.finRange edgeCount))
  funext e
  exact parity_one_key keys uniqueKeys (label e) (listed e)
    (fun key => crossing (edges e) (selected key)) (bits e)

theorem nonzero_selection_requires_whole_blocks
    (edges : Edges Vertex edgeCount) (label : Fin edgeCount → Collection)
    (keys : List Collection) (uniqueKeys : keys.Nodup) (listed : ∀ e, label e ∈ keys)
    (selected : Collection → List Vertex) (unique : ∀ key, (selected key).Nodup)
    (nonzero : fairMean (collectionsProduct edges label keys selected) ≠ 0)
    (key : Collection) (block : List Vertex)
    (subset : ∀ v, v ∈ selected key → v ∈ block)
    (connected : ∀ v w, v ∈ block → w ∈ block →
      ReachableUsing edges (fun e => label e = key) v w) :
    selected key = [] ∨ ∀ w, w ∈ block → w ∈ selected key := by
  classical
  rw [collections_mean edges label keys uniqueKeys listed selected unique] at nonzero
  have noCrossing (e : Fin edgeCount) (inBlock : label e = key) :
      crossing (edges e) (selected key) ≠ true := by
    intro crosses
    have existsCrossing : ∃ e, crossing (edges e) (selected (label e)) = true :=
      ⟨e, by simpa only [inBlock] using crosses⟩
    exact nonzero (ite_eq_left existsCrossing)
  cases hs : selected key with
  | nil => exact Or.inl rfl
  | cons head tail =>
    apply Or.inr
    intro w inBlock
    have first : head ∈ selected key := by rw [hs]; exact List.mem_cons_self
    simpa only [hs] using
      (membership_constant_on_paths edges (selected key) noCrossing
        (connected head w (subset head first) inBlock)).mp first

theorem complete_selection_mean_one
    (edges : Edges Vertex edgeCount) (label : Fin edgeCount → Collection)
    (keys : List Collection) (uniqueKeys : keys.Nodup) (listed : ∀ e, label e ∈ keys)
    (selected : Collection → List Vertex) (unique : ∀ key, (selected key).Nodup)
    (block : Collection → List Vertex)
    (allEndpoints : ∀ e, (edges e).1 ∈ block (label e) ∧ (edges e).2 ∈ block (label e))
    (complete : ∀ key, selected key = [] ∨ ∀ w, w ∈ block key → w ∈ selected key) :
    fairMean (collectionsProduct edges label keys selected) = 1 := by
  classical
  rw [collections_mean edges label keys uniqueKeys listed selected unique]
  apply ite_eq_right
  rintro ⟨e, crosses⟩
  rcases complete (label e) with empty | whole
  · simp [crossing, empty] at crosses
  · simp [crossing, whole _ (allEndpoints e).1, whole _ (allEndpoints e).2] at crosses

omit [DecidableEq Vertex] [DecidableEq Collection] in
theorem selected_blocks_disjoint
    (choose : Vertex → Option Collection) (selected : Collection → List Vertex)
    (records : ∀ key v, v ∈ selected key ↔ choose v = some key)
    {first second : Collection} (different : first ≠ second) :
    ∀ v, v ∈ selected first → v ∉ selected second := by
  intro v hFirst hSecond
  exact different (Option.some.inj ((records first v).mp hFirst |>.symm.trans ((records second v).mp hSecond)))

end Selections

#print axioms fairMean_masked_parity
#print axioms selected_product_eq_crossing
#print axioms vertex_sign_depends_on_incident_edges
#print axioms proper_subset_mean_zero
#print axioms full_block_mean_one
#print axioms nonzero_selection_requires_whole_blocks
#print axioms complete_selection_mean_one
#print axioms selected_blocks_disjoint

end CtfLean.EdgeSignMoments
