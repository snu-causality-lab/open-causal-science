import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.MinimalPathTriples

/-! Positional facts for a contiguous section of a simple path. -/

namespace CtfLean.DiscriminatingSectionPositions

open MinimalDiscrimination DiscriminatingIntervalOrder

variable {V : Type}

theorem sections_compose {whole middle part : List V}
    (large : SectionOf whole middle) (small : SectionOf middle part) : SectionOf whole part := by
  obtain ⟨left, right, rfl⟩ := large
  obtain ⟨innerLeft, innerRight, rfl⟩ := small
  exact ⟨left ++ innerLeft, innerRight ++ right, by simp only [List.append_assoc]⟩

theorem reverse_section {whole part : List V} (contains : SectionOf whole part) :
    SectionOf whole.reverse part.reverse := by
  obtain ⟨left, right, rfl⟩ := contains
  exact ⟨right.reverse, left.reverse, by simp only [List.reverse_append, List.append_assoc]⟩

theorem section_member {whole part : List V} {x : V} (contains : SectionOf whole part) (present : x ∈ part) :
    x ∈ whole := by
  obtain ⟨left, right, rfl⟩ := contains
  exact List.mem_append_left _ (List.mem_append_right _ present)

theorem section_nodup {whole part : List V} (contains : SectionOf whole part)
    (simple : whole.Nodup) : part.Nodup := by
  obtain ⟨left, right, rfl⟩ := contains
  exact ((List.sublist_append_right left part).trans (List.sublist_append_left _ right)).nodup simple

variable [DecidableEq V]

theorem index_unique {whole : List V} {x y : V} (first : x ∈ whole) (second : y ∈ whole)
    (indexSame : whole.idxOf x = whole.idxOf y) : x = y := by
  have xIndex := List.idxOf_lt_length_of_mem first
  have yIndex := List.idxOf_lt_length_of_mem second
  have actualX : whole[whole.idxOf x]? = some x :=
    (List.getElem?_eq_getElem xIndex).trans (congrArg some (List.getElem_idxOf xIndex))
  have actualY : whole[whole.idxOf y]? = some y :=
    (List.getElem?_eq_getElem yIndex).trans (congrArg some (List.getElem_idxOf yIndex))
  rw [indexSame, actualY] at actualX
  exact (Option.some.inj actualX).symm

private theorem index_at_occurrence {before after : List V} {x : V}
    (simple : (before ++ x :: after).Nodup) :
    (before ++ x :: after).idxOf x = before.length := by
  have absent : x ∉ before := fun inside =>
    (List.nodup_append.mp simple).2.2 x inside x List.mem_cons_self rfl
  simp only [List.idxOf_append, absent, ite_false, List.idxOf_cons_self, Nat.zero_add]

theorem index_of_reverse {whole : List V} {x : V} (simple : whole.Nodup) (present : x ∈ whole) :
    whole.reverse.idxOf x + whole.idxOf x + 1 = whole.length := by
  obtain ⟨before, after, rfl⟩ := List.append_of_mem present
  have oldIndex := index_at_occurrence simple
  have newForm : (before ++ x :: after).reverse = after.reverse ++ x :: before.reverse := by
    simp only [List.reverse_append, List.reverse_cons, List.append_assoc, List.singleton_append]
  have flipped : (before ++ x :: after).reverse.Nodup :=
    List.pairwise_reverse.mpr (simple.imp (fun distinct => Ne.symm distinct))
  rw [newForm] at flipped
  rw [oldIndex, newForm, index_at_occurrence flipped,
    List.length_reverse, List.length_append, List.length_cons]
  omega

private theorem index_offset_in_section {head part tail : List V} {x : V}
    (simple : (head ++ part ++ tail).Nodup) (present : x ∈ part) :
    (head ++ part ++ tail).idxOf x = head.length + part.idxOf x := by
  rw [List.append_assoc] at simple ⊢
  have absent : x ∉ head := fun mem =>
    (List.nodup_append.mp simple).2.2 _ mem _ (List.mem_append_left _ present) rfl
  rw [List.idxOf_append, ite_eq_right absent, List.idxOf_append, ite_eq_left present, Nat.add_comm]

theorem index_of_window_start {whole front suffix main : List V} {x : V}
    (simple : whole.Nodup) (shape : whole = front ++ (x :: main) ++ suffix) :
    whole.idxOf x = front.length := by
  subst whole
  rw [List.append_assoc, List.cons_append] at simple ⊢
  exact index_at_occurrence simple

/-- The local coordinates of the source, center and last endpoint,
with membership in the parent run exactly equivalent to falling between
the source and the center. -/
theorem section_positions {whole parents : List V} {source center endpoint : V}
    (simple : whole.Nodup)
    (contains : SectionOf whole (source :: (parents ++ [center, endpoint]))) :
    whole.idxOf source < whole.idxOf center ∧
    whole.idxOf endpoint = whole.idxOf center + 1 ∧
    ∀ x, x ∈ parents ↔ (whole.idxOf source < whole.idxOf x ∧ whole.idxOf x < whole.idxOf center) := by
  obtain ⟨before, after, rfl⟩ := contains
  let part := source :: (parents ++ [center, endpoint])
  have partSimple : part.Nodup :=
    section_nodup ⟨before, after, rfl⟩ simple
  have relativeSource : part.idxOf source = 0 := List.idxOf_cons_self
  have relativeCenter : part.idxOf center = parents.length + 1 := by
    have same : part = (source :: parents) ++ center :: [endpoint] := rfl
    rw [same]
    exact index_at_occurrence (same ▸ partSimple)
  have relativeEndpoint : part.idxOf endpoint = parents.length + 2 := by
    have same : part = (source :: (parents ++ [center])) ++ endpoint :: [] := by
      simp only [part, List.cons_append, List.append_assoc, List.nil_append]
    rw [same, index_at_occurrence (same ▸ partSimple), List.length_cons, List.length_append]
    rfl
  have idxSource : (before ++ part ++ after).idxOf source = before.length := by
    rw [index_offset_in_section simple List.mem_cons_self, relativeSource, Nat.add_zero]
  have idxCenter : (before ++ part ++ after).idxOf center = before.length + parents.length + 1 := by
    rw [index_offset_in_section simple
      (List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)), relativeCenter]
    omega
  have idxEndpoint : (before ++ part ++ after).idxOf endpoint = before.length + parents.length + 2 := by
    rw [index_offset_in_section simple (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))), relativeEndpoint]
    omega
  change (before ++ part ++ after).idxOf source < (before ++ part ++ after).idxOf center ∧
    (before ++ part ++ after).idxOf endpoint = (before ++ part ++ after).idxOf center + 1 ∧ _
  refine ⟨by omega, by omega, ?_⟩
  intro x
  change x ∈ parents ↔ ((before ++ part ++ after).idxOf source < (before ++ part ++ after).idxOf x ∧
    (before ++ part ++ after).idxOf x < (before ++ part ++ after).idxOf center)
  rw [idxSource, idxCenter]
  have idxInParents (member : x ∈ parents) :
      (before ++ part ++ after).idxOf x = before.length + (1 + parents.idxOf x) := by
    have notSource : x ≠ source := fun equal =>
      (List.nodup_cons.mp partSimple).1 (List.mem_append_left _ (equal ▸ member))
    have notSourceEq : (source == x) = false := by simp [Ne.symm notSource]
    rw [index_offset_in_section simple (List.mem_cons_of_mem _ (List.mem_append_left _ member))]
    change before.length + (source :: (parents ++ [center, endpoint])).idxOf x = _
    rw [List.idxOf_cons, notSourceEq, List.idxOf_append, ite_eq_left member]
    simp <;> omega
  constructor
  · intro member
    have inside := List.idxOf_lt_length_of_mem member
    rw [idxInParents member]
    omega
  · rintro ⟨afterSource, beforeCenter⟩
    by_cases startsBefore : x ∈ before
    · have indEarly : (before ++ part ++ after).idxOf x = before.idxOf x := by
        rw [List.append_assoc, List.idxOf_append, ite_eq_left startsBefore]
      have withinBefore := List.idxOf_lt_length_of_mem startsBefore
      omega
    by_cases inPart : x ∈ part
    · rcases List.mem_cons.mp inPart with atSource | inside
      · subst x
        rw [idxSource] at afterSource
        omega
      · rcases List.mem_append.mp inside with within | ends
        · exact within
        · rcases List.mem_cons.mp ends with rfl | atEndpoint
          · rw [idxCenter] at beforeCenter
            omega
          · have equal := List.mem_singleton.mp atEndpoint
            subst x
            rw [idxEndpoint] at beforeCenter
            omega
    · have indexLate : (before ++ part ++ after).idxOf x =
          after.idxOf x + (before.length + part.length) := by
        have notEarlier : x ∉ before ++ part := fun has =>
          (List.mem_append.mp has).elim startsBefore inPart
        rw [List.idxOf_append, ite_eq_right notEarlier, List.length_append]
      have shape : part.length = parents.length + 3 := by
        simp only [part, List.length_cons, List.length_append, List.length_nil]
      omega

#print axioms index_of_reverse
#print axioms section_positions

end CtfLean.DiscriminatingSectionPositions
