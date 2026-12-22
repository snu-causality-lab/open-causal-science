import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.Adjustment.Joint.HiddenTerminalCuts

/-!
# Residual moral graph and terminal compression

Proves the two graph operations used before the paper's terminal-feasibility
argument, independently of adjustment validity. The construction still
takes the ancestral selections and the terminal support of added residual
edges as inputs. It does not assert the causal moralization criterion.
-/

namespace NPAdjustment.HiddenTerminalCuts

def ParentClosed (parent : Edges α) (selected : Vertices α) : Prop :=
  ∀ ⦃x y⦄, parent x y → selected y → selected x

/-- An undirected moral edge from an arrow or a common child in the selection. -/
def MoralEdge (parent : Edges α) (selected : Vertices α) : Edges α :=
  fun x y => x ≠ y ∧ selected x ∧ selected y ∧
    (parent x y ∨ parent y x ∨ ∃ c, selected c ∧ parent x c ∧ parent y c)

def Residual (edge : Edges α) (deleted : Vertices α) : Edges α :=
  fun x y => edge x y ∧ ¬ deleted x ∧ ¬ deleted y

theorem moral_mono {parent : Edges α} {left right : Vertices α}
    (h : Subset left right) {x y : α} (edge : MoralEdge parent left x y) :
    MoralEdge parent right x y := by
  obtain ⟨ne, hx, hy, link⟩ := edge
  refine ⟨ne, h hx, h hy, ?_⟩
  rcases link with direct | reverse | ⟨c, hc, pxc, pyc⟩
  · exact .inl direct
  · exact .inr (.inl reverse)
  · exact .inr (.inr ⟨c, h hc, pxc, pyc⟩)

/-- The arrow's child, or the common child of a moral edge, selects one
ancestor-closed member of the union that already contains that edge. -/
theorem moral_union_iff (parent : Edges α) {ι : Type v} (f : ι → Vertices α)
    (closed : ∀ i, ParentClosed parent (f i)) (x y : α) :
    MoralEdge parent (fun a => ∃ i, f i a) x y ↔ ∃ i, MoralEdge parent (f i) x y := by
  constructor
  · rintro ⟨ne, hx, hy, direct | reverse | ⟨c, hc, pxc, pyc⟩⟩
    · obtain ⟨i, h⟩ := hy
      exact ⟨i, ne, closed i direct h, h, .inl direct⟩
    · obtain ⟨i, h⟩ := hx
      exact ⟨i, ne, h, closed i reverse h, .inr (.inl reverse)⟩
    · obtain ⟨i, h⟩ := hc
      exact ⟨i, ne, closed i pxc h, closed i pyc h, .inr (.inr ⟨c, h, pxc, pyc⟩)⟩
  · rintro ⟨i, h⟩
    exact moral_mono (by intro a ha; exact ⟨i, ha⟩) h

/-- Deleting the same allowed set after moralization commutes with the union. -/
theorem residual_moral_union (parent : Edges α) {ι : Type v}
    (f : ι → Vertices α) (closed : ∀ i, ParentClosed parent (f i))
    (deleted : Vertices α) :
    Residual (MoralEdge parent (fun a => ∃ i, f i a)) deleted =
      (fun x y => ∃ i, Residual (MoralEdge parent (f i)) deleted x y) := by
  funext x y
  apply propext
  constructor
  · rintro ⟨edge, hx, hy⟩
    obtain ⟨i, h⟩ := (moral_union_iff parent f closed x y).mp edge
    exact ⟨i, h, hx, hy⟩
  · rintro ⟨i, edge, hx, hy⟩
    exact ⟨(moral_union_iff parent f closed x y).mpr ⟨i, edge⟩, hx, hy⟩

def EdgeUnion (first second : Edges α) : Edges α := fun x y => first x y ∨ second x y

theorem Reach.append {edge : Edges α}
    (first : Reach edge x y) (second : Reach edge y z) : Reach edge x z := by
  induction second with
  | refl => exact first
  | step _ direction ih => exact .step ih direction

theorem Reach.reverse {edge : Edges α} {x y : α}
    (path : Reach edge x y) : Reach edge y x := by
  induction path with
  | refl => exact .refl
  | step _ direction ih =>
      rcases direction with fwd | rev
      · exact (Reach.step .refl (.inr fwd)).append ih
      · exact (Reach.step .refl (.inl rev)).append ih

theorem Reach.inclusion {first second : Edges α}
    (included : ∀ ⦃a b⦄, first a b → second a b) (path : Reach first x y) :
    Reach second x y := by
  induction path with
  | refl => exact .refl
  | step _ direction ih =>
      rcases direction with fwd | rev
      · exact .step ih (.inl (included fwd))
      · exact .step ih (.inr (included rev))

/-- Replace each baseline component by the clique on its terminal vertices.
The harmless diagonal provides a compressed length-zero baseline path. -/
def Compress (baseline : Edges V) (terminal : T → V) : Edges T :=
  fun a b => Reach baseline (terminal a) (terminal b)

/-- Added edges in the full residual graph have only terminal endpoints. -/
def Expand (terminal : T → V) (added : Edges T) : Edges V :=
  fun x y => ∃ a b, terminal a = x ∧ terminal b = y ∧ added a b

/-- Fold a full walk, keeping its trailing baseline stretch pending until
another added edge is met. Every added edge starts and ends at a terminal. -/
theorem fold_full_reach {baseline : Edges V} {terminal : T → V} {added : Edges T}
    {start : T} {x : V}
    (path : Reach (EdgeUnion baseline (Expand terminal added)) (terminal start) x) :
    ∃ last, Reach (EdgeUnion (Compress baseline terminal) added) start last ∧
      Reach baseline (terminal last) x := by
  induction path with
  | refl => exact ⟨start, .refl, .refl⟩
  | @step x y _ direction ih =>
      obtain ⟨last, folded, pending⟩ := ih
      rcases direction with fwd | rev
      · rcases fwd with base | ⟨s, t, hs, ht, edge⟩
        · exact ⟨last, folded, .step pending (.inl base)⟩
        · have b : Compress baseline terminal last s := by
            change Reach baseline (terminal last) (terminal s)
            rw [hs]
            exact pending
          refine ⟨t, .step (.step folded (.inl (.inl b))) (.inl (.inr edge)), ?_⟩
          rw [← ht]
          exact .refl
      · rcases rev with base | ⟨s, t, hs, ht, edge⟩
        · exact ⟨last, folded, .step pending (.inr base)⟩
        · have b : Compress baseline terminal last t := by
            change Reach baseline (terminal last) (terminal t)
            rw [ht]
            exact pending
          refine ⟨s, .step (.step folded (.inl (.inl b))) (.inr (.inr edge)), ?_⟩
          rw [← hs]
          exact .refl

theorem expand_terminal_reach {baseline : Edges V} {terminal : T → V} {added : Edges T}
    {a b : T} (path : Reach (EdgeUnion (Compress baseline terminal) added) a b) :
    Reach (EdgeUnion baseline (Expand terminal added)) (terminal a) (terminal b) := by
  induction path with
  | refl => exact .refl
  | @step x y _ direction ih =>
      rcases direction with fwd | rev
      · rcases fwd with base | add
        · exact ih.append (base.inclusion (by intro s t e; exact .inl e))
        · exact .step ih (.inl (.inr ⟨x, y, rfl, rfl, add⟩))
      · rcases rev with base | add
        · have baseReach : Reach baseline (terminal y) (terminal x) := base
          exact ih.append (baseReach.reverse.inclusion (by intro s t e; exact .inl e))
        · exact .step ih (.inr (.inr ⟨y, x, rfl, rfl, add⟩))

/-- Compression and expansion preserve reachability of any two terminals. -/
theorem terminal_compression_iff (baseline : Edges V) (terminal : T → V)
    (added : Edges T) (a b : T) :
    Reach (EdgeUnion baseline (Expand terminal added)) (terminal a) (terminal b) ↔
      Reach (EdgeUnion (Compress baseline terminal) added) a b := by
  constructor
  · intro path
    obtain ⟨last, folded, pending⟩ := fold_full_reach path
    exact .step folded (.inl (.inl pending))
  · exact expand_terminal_reach

#print axioms residual_moral_union
#print axioms terminal_compression_iff

end NPAdjustment.HiddenTerminalCuts
