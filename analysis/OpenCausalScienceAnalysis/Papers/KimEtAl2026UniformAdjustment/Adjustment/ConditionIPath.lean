import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.SufficiencyGraph

/-! Equivalence of the marked-path and terminal-search presentations of Condition I. -/

namespace NPAdjustment.ConditionIPath

open CtfLean.BowDownward CtfLean.MaximalProjectionCompletion CtfLean.MSeparation
open NPAdjustment.HiddenTerminalCuts
open NPAdjustment.ConditionII

variable {V : Type}

def Adjacent (g : Diagram V) (s t : V) := markedEdge g s true t true

private theorem to_shape {g : Diagram V} {coll : V → Prop}
    {s t : V} {i o : Bool} {inner : List V} (p : ColliderPath g coll s i t o inner) :
    i = true → o = true →
      (∀ v ∈ inner, coll v) ∧ (s :: (inner ++ [t])).Nodup ∧ Chain (Adjacent g) s inner t := by
  induction p with
  | single ne edge =>
    rintro rfl rfl
    exact ⟨fun _ h => (List.not_mem_nil h).elim, by simp [ne], edge⟩
  | prepend ne endNe notIn edge side _ ih =>
    rintro rfl rfl
    obtain ⟨membership, nodup, chain⟩ := ih rfl rfl
    refine ⟨?_, List.nodup_cons.mpr ⟨?_, nodup⟩, edge, chain⟩
    · intro v h
      rcases List.mem_cons.mp h with rfl | present
      · exact side
      · exact membership v present
    · simp [ne, endNe, notIn]

private theorem from_shape {g : Diagram V} {coll : V → Prop} {s t : V} {inner : List V}
    (membership : ∀ v ∈ inner, coll v) (nodup : (s :: (inner ++ [t])).Nodup)
    (steps : Chain (Adjacent g) s inner t) : ColliderPath g coll s true t true inner := by
  induction inner generalizing s with
  | nil =>
    have ne : s ≠ t := by simpa using (List.nodup_cons.mp nodup).1
    exact .single ne steps
  | cons next rest ih =>
    obtain ⟨head, tail⟩ := List.nodup_cons.mp nodup
    have head' : s ≠ next ∧ s ∉ rest ∧ s ≠ t := by
      simpa [List.mem_append] using head
    exact .prepend head'.1 head'.2.2 head'.2.1 steps.1
      (membership next List.mem_cons_self)
      (ih (fun v hv => membership v (List.mem_cons_of_mem _ hv)) tail steps.2)

private theorem reverse_within {g : Diagram V} {coll selected : V → Prop}
    {s t : V} {inner : List V} (p : ColliderPath g coll s true t true inner)
    (selectedInner : ∀ v ∈ inner, selected v) :
    ∃ reversed, ColliderPath g (fun v => coll v ∧ selected v) t true s true reversed := by
  have all : ∀ v ∈ inner, coll v := (to_shape p rfl rfl).1
  have different : t ≠ s := fun eq => (List.nodup_cons.mp (to_shape p rfl rfl).2.1).1
    (List.mem_append.mpr (.inr (List.mem_singleton.mpr eq.symm)))
  have strengthened : ColliderWalk g (fun v => coll v ∧ selected v) s true t true inner :=
    collider_walk_refines (ColliderPath.walk p)
    (fun v hv _ => ⟨all v hv, selectedInner v hv⟩)
  obtain ⟨i,o,reversed,path,first,last⟩ := simplify_collider_walk strengthened.reverse different
  rw [first rfl, last rfl] at path
  exact ⟨reversed, path⟩

/-- The two path conventions agree for any validity predicate. -/
theorem condition_i_path_iff (g : Diagram V) (a y : V) (valid : (V → Prop) → Prop) :
    (∃ n w inner z, ExcludedBoundary g a y n ∧ CausalRoot g a y w ∧
      ColliderPath g (RungeColliders g a y) w true n true inner ∧ valid z ∧
      z n ∧ (∀ v ∈ inner, z v)) ↔
    TerminalProblem.ConditionIFails valid (Adjacent g)
      (ExcludedBoundary g a y) (RungeColliders g a y) (CausalRoot g a y) := by
  constructor
  · rintro ⟨n,w,inside,z,boundary,root,path,validZ,zN,contained⟩
    obtain ⟨reverse, reversed⟩ := reverse_within path contained
    obtain ⟨innerColliders, simple, chain⟩ := to_shape reversed rfl rfl
    refine ⟨n,reverse,w,⟨boundary,root,?_,simple,chain⟩,z,validZ,?_⟩
    · exact fun v hv => (innerColliders v hv).1
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact zN
      · exact (innerColliders v hv).2
  · rintro ⟨n,inside,w,⟨boundary,root,colls,simple,chain⟩,z,validZ,contained⟩
    have path := from_shape colls simple chain
    obtain ⟨reverse, reversed⟩ :=
      reverse_within path (fun v hv => contained (List.mem_cons_of_mem n hv))
    exact ⟨n,w,reverse,z,boundary,root,collider_weaken reversed (fun _ h => h.1),
      validZ,contained List.mem_cons_self,fun v hv => (collider_internal_membership reversed hv).2⟩

end NPAdjustment.ConditionIPath

#print axioms NPAdjustment.ConditionIPath.condition_i_path_iff
