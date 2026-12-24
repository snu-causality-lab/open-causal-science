import Std

namespace CtfLean.ControlledRowGuards

variable {V : Type} (arrow : V → V → Prop) (C : V → Prop)

def ParentOf (p : V) : Prop := ∃ v, C v ∧ arrow p v

def NonSink (p : V) : Prop := C p ∧ ParentOf arrow C p

def ExternalParent (p : V) : Prop := ¬ C p ∧ ParentOf arrow C p

def Sink (p : V) : Prop := C p ∧ ¬ ParentOf arrow C p

theorem parent_iff_nonSink_or_external (p : V) :
    ParentOf arrow C p ↔ NonSink arrow C p ∨ ExternalParent arrow C p := by
  classical
  constructor
  · intro hp
    by_cases h : C p
    · exact Or.inl ⟨h, hp⟩
    · exact Or.inr ⟨h, hp⟩
  · rintro (⟨_, hp⟩ | ⟨_, hp⟩)
    exact hp
    exact hp

theorem sink_never_in_component_row (p v : V) (hp : Sink arrow C p) (hv : C v) :
    ¬ arrow p v := fun h => hp.2 ⟨v, hv, h⟩

variable {Val : V → Type}

/-- A target context on the tail. The tail is the disjoint union of
    non-sinks of C and its external parents. Values retain their vertex sorts. -/
abbrev Context (Val : V → Type) := (p : V) → ParentOf arrow C p → Val p

def RowAgrees (x : (p : V) → Val p) (target : Context arrow C Val)
    (v : {v // C v}) : Prop :=
  ∀ p (e : arrow p v.val), x p = target p ⟨v.val, v.property, e⟩

def ContextAgrees (x : (p : V) → Val p) (target : Context arrow C Val) : Prop :=
  ∀ p (hp : ParentOf arrow C p), x p = target p hp

theorem all_rows_iff_context (x : (p : V) → Val p) (target : Context arrow C Val) :
    (∀ v, RowAgrees arrow C x target v) ↔ ContextAgrees arrow C x target := by
  constructor
  · intro h p hp
    obtain ⟨v, hv, he⟩ := hp
    exact h ⟨v, hv⟩ p he
  · intro h ⟨v, hv⟩ p he
    exact h p ⟨v, hv, he⟩

/-- Changing only directed sinks cannot change agreement with the tail. -/
theorem context_agrees_congr (x y : (p : V) → Val p) (target : Context arrow C Val)
    (h : ∀ p, ¬ Sink arrow C p → x p = y p) :
    ContextAgrees arrow C x target ↔ ContextAgrees arrow C y target := by
  constructor
  · intro hx p hp
    rw [← h p (fun hs => hs.2 hp)]
    exact hx p hp
  · intro hy p hp
    rw [h p (fun hs => hs.2 hp)]
    exact hy p hp

noncomputable def indicator {K : Type} [Zero K] [One K] (q : Prop) : K := by
  classical
  exact if q then 1 else 0

theorem indicator_of_true {K : Type} [Zero K] [One K] {q : Prop} (h : q) :
    (indicator q : K) = 1 := by
  classical
  simp [indicator, h]

theorem indicator_of_false {K : Type} [Zero K] [One K] {q : Prop} (h : ¬ q) :
    (indicator q : K) = 0 := by
  classical
  simp [indicator, h]

noncomputable def product {I K : Type} [One K] [Mul K] (f : I → K) (rows : List I) : K :=
  rows.foldr (fun i val => f i * val) 1

theorem product_indicators {I K : Type} [Zero K] [One K] [Mul K]
    (oneMul : ∀ a : K, 1 * a = a) (zeroMul : ∀ a : K, 0 * a = 0)
    (q : I → Prop) (rows : List I) :
    product (fun i => (indicator (q i) : K)) rows =
      indicator (∀ i ∈ rows, q i) := by
  classical
  induction rows with
  | nil =>
    exact (indicator_of_true (by simp)).symm
  | cons a rows ih =>
    change indicator (q a) * product (fun i => indicator (q i)) rows = _
    rw [ih]
    by_cases h : q a
    · rw [indicator_of_true h, oneMul]
      have iffTail : (∀ i ∈ rows, q i) ↔ (∀ i ∈ a :: rows, q i) := by
        simp [h]
      rw [propext iffTail]
    · rw [indicator_of_false h, zeroMul, indicator_of_false (fun hall => h (hall a (by simp)))]

/-- The product of one local parent-row guard per random vertex is
    precisely the combined non-sink and external-parent context guard. -/
theorem local_guard_product_eq_context {K : Type} [Zero K] [One K] [Mul K]
    (oneMul : ∀ a : K, 1 * a = a) (zeroMul : ∀ a : K, 0 * a = 0)
    (x : (p : V) → Val p) (target : Context arrow C Val)
    (rows : List {v // C v}) (covers : ∀ v, v ∈ rows) :
    product (fun v => (indicator (RowAgrees arrow C x target v) : K)) rows =
      indicator (ContextAgrees arrow C x target) := by
  rw [product_indicators oneMul zeroMul]
  exact congrArg indicator (propext
    ⟨fun h => (all_rows_iff_context arrow C x target).mp (fun v => h v (covers v)),
     fun h v _ => (all_rows_iff_context arrow C x target).mpr h v⟩)

theorem product_congr {I K : Type} [One K] [Mul K]
    (f g : I → K) (rows : List I) (h : ∀ i ∈ rows, f i = g i) :
    product f rows = product g rows := by
  induction rows with
  | nil => rfl
  | cons i rows ih =>
    change f i * product f rows = g i * product g rows
    rw [h i (List.Mem.head _), ih (fun j hj => h j (List.Mem.tail _ hj))]

theorem product_eq_zero_of_mem {I K : Type} [Zero K] [One K] [Mul K]
    (zeroMul : ∀ a : K, 0 * a = 0) (mulZero : ∀ a : K, a * 0 = 0)
    (f : I → K) (rows : List I) (v : I) (hv : v ∈ rows) (hz : f v = 0) :
    product f rows = 0 := by
  induction rows with
  | nil => cases hv
  | cons i rows ih =>
    change f i * product f rows = 0
    rcases List.mem_cons.mp hv with rfl | ht
    · rw [hz, zeroMul]
    · rw [ih ht, mulZero]

noncomputable def sinkWeights {K : Type} [One K] (x : (p : V) → Val p)
    (contrast : (p : V) → Val p → K) (v : {v // C v}) : K := by
  classical
  exact if Sink arrow C v.val then contrast v.val (x v.val) else 1

/-- The product of the guarded local contrasts is the sink contrast
    product times the context guard. A non-sink contrast is normalized
    to one at the selected output in the tail context. -/
theorem guarded_contrast_product_eq_context_basis {K : Type} [Zero K] [One K] [Mul K]
    (zeroMul : ∀ a : K, 0 * a = 0) (mulZero : ∀ a : K, a * 0 = 0)
    (mulOne : ∀ a : K, a * 1 = a)
    (x : (p : V) → Val p) (target : Context arrow C Val)
    (contrast : (p : V) → Val p → K)
    (normalize : ∀ (v : {v // C v}) (hp : ParentOf arrow C v.val),
      contrast v.val (target v.val hp) = 1)
    (rows : List {v // C v}) (covers : ∀ v, v ∈ rows) :
    product (fun v => contrast v.val (x v.val) * indicator (RowAgrees arrow C x target v)) rows =
      product (sinkWeights arrow C x contrast) rows * indicator (ContextAgrees arrow C x target) := by
  classical
  by_cases hctx : ContextAgrees arrow C x target
  · rw [indicator_of_true hctx, mulOne]
    apply product_congr
    intro v _
    have hrow := (all_rows_iff_context arrow C x target).mpr hctx v
    rw [indicator_of_true hrow, mulOne]
    by_cases hs : Sink arrow C v.val
    · simp [sinkWeights, hs]
    · have hp : ParentOf arrow C v.val := by
        by_cases h : ParentOf arrow C v.val
        · exact h
        · exact False.elim (hs ⟨v.property, h⟩)
      simp only [sinkWeights, hs, ite_false]
      rw [hctx v.val hp]
      exact normalize v hp
  · rw [indicator_of_false hctx, mulZero]
    have hBad : ∃ v, ¬ RowAgrees arrow C x target v := by
      apply Classical.byContradiction
      intro hNo
      apply hctx
      apply (all_rows_iff_context arrow C x target).mp
      intro v
      apply Classical.byContradiction
      intro hv
      exact hNo ⟨v, hv⟩
    obtain ⟨v, hv⟩ := hBad
    apply product_eq_zero_of_mem zeroMul mulZero _ rows v (covers v)
    rw [indicator_of_false hv, mulZero]

#print axioms parent_iff_nonSink_or_external
#print axioms sink_never_in_component_row
#print axioms all_rows_iff_context
#print axioms context_agrees_congr
#print axioms local_guard_product_eq_context
#print axioms guarded_contrast_product_eq_context_basis

end CtfLean.ControlledRowGuards
