import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.IntrinsicSinks

/-! An ancestral marginal of a random set is reached by fixing its
nonancestors in decreasing topological rank. -/

namespace CtfLean.IdentifyAncestralFixing

open IntrinsicSinks

variable {V : Type} {G : Graph V}

private theorem fix_ancestral_by_rank {T A : Vertices V} (rank : V → Nat)
    (increasing : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (closed : ∀ ⦃x y⦄, T x → A y → G.directed x y → A x)
    (R : Vertices V) (order : List V) (inside : ∀ v, R v → T v)
    (keep : ∀ v, A v → R v) (membership : ∀ v, v ∈ order ↔ R v ∧ ¬ A v)
    (unique : order.Nodup) (descending : order.Pairwise (fun x y => rank y ≤ rank x)) :
    FixSeq G R order A := by
  classical
  induction order generalizing R with
  | nil =>
    have same : R = A := by
      funext v
      apply propext
      refine ⟨fun h => Classical.byContradiction fun missing =>
        List.not_mem_nil ((membership v).mpr ⟨h, missing⟩), keep v⟩
    rw [same]
    exact .nil
  | cons x tail ih =>
    obtain ⟨notInTail, uniqTail⟩ := List.nodup_cons.mp unique
    obtain ⟨maximal, rankedTail⟩ := List.pairwise_cons.mp descending
    have hx := (membership x).mp (List.mem_cons_self)
    have isSink : Sink G R x := by
      intro y hy edge
      have missed : ¬ A y := fun selected => hx.2 (closed (inside x hx.1) selected edge)
      rcases List.mem_cons.mp ((membership y).mpr ⟨hy, missed⟩) with rfl | belongs
      · exact Nat.lt_irrefl _ (increasing edge)
      · exact (Nat.not_lt_of_ge (maximal y belongs)) (increasing edge)
    refine .cons (fixable_of_sink (fun _ h => h) hx.1 isSink)
      (ih (erase R x) (fun v h => inside v h.1) ?_ ?_ uniqTail rankedTail)
    · intro v hv
      exact ⟨keep v hv, fun same => hx.2 (same ▸ hv)⟩
    · intro v
      constructor
      · intro hv
        have old := (membership v).mp (List.mem_cons_of_mem x hv)
        exact ⟨⟨old.1, fun same => notInTail (same ▸ hv)⟩, old.2⟩
      · rintro ⟨⟨hv, different⟩, outside⟩
        exact (List.mem_cons.mp ((membership v).mpr ⟨hv, outside⟩)).resolve_left different

/-- Inclusive directed ancestry, restricted to the current random set. -/
def ancestors (G : Graph V) (current target : Vertices V) : Vertices V :=
  fun v => current v ∧ ∃ d, target d ∧ Walk (arrow G current) v d

theorem target_in_ancestors {T C : Vertices V} (inside : ∀ v, C v → T v) :
    ∀ v, C v → ancestors G T C v :=
  fun v h => ⟨inside v h, v, h, .refl v⟩

theorem exists_fixing_to_ancestors {T C : Vertices V} (rank : V → Nat)
    (increasing : ∀ ⦃x y⦄, G.directed x y → rank x < rank y)
    (vertices : List V) (all : ∀ v, v ∈ vertices) :
    ∃ order, FixSeq G T order (ancestors G T C) := by
  obtain ⟨order, unique, descending, covers⟩ :=
    FiniteLists.ranked_selection vertices all (fun x => T x ∧ ¬ ancestors G T C x) rank
  refine ⟨order, fix_ancestral_by_rank rank increasing (fun {x y} hx hy edge => ?_)
    T order (fun _ h => h) (fun _ h => h.1) covers unique descending⟩
  obtain ⟨yIn, d, hd, fromY⟩ := hy
  exact ⟨hx, d, hd, (Walk.tail (.refl x) ⟨edge, yIn⟩).trans fromY⟩

#print axioms exists_fixing_to_ancestors

end CtfLean.IdentifyAncestralFixing
