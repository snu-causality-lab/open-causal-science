import Mathlib.Order.Partition.Finpartition

/-!
# Finest Cartesian partition of a nonempty event

Evidence Appendix D's Cartesian meet argument. The event is already
expressed on the retained coordinates. The coordinate types may differ
and need not themselves be finite. A partition is finer when each of its
blocks is contained in a block of the other partition.
-/

namespace CtfLean.CartesianPartitions

universe u v

variable {Index : Type u} [DecidableEq Index] {active : Finset Index}
variable {Value : Index → Type v}

abbrev Row (active : Finset Index) (Value : Index → Type v) :=
  (coordinate : ↥active) → Value coordinate.val

def AgreesOn (block : Finset Index) (left right : Row active Value) : Prop :=
  ∀ coordinate : ↥active, coordinate.val ∈ block → left coordinate = right coordinate

/-- The event contains the recombination exactly when every block
projection occurs in a tuple from the event. -/
def Cartesian (event : Row active Value → Prop) (partition : Finpartition active) : Prop :=
  ∀ row, event row ↔ ∀ block ∈ partition.parts, ∃ original, event original ∧
    AgreesOn block row original

variable {event : Row active Value → Prop}

theorem meet_part_iff (p q : Finpartition active) (block : Finset Index) :
    block ∈ (p ⊓ q).parts ↔ block.Nonempty ∧
      ∃ left ∈ p.parts, ∃ right ∈ q.parts, left ∩ right = block := by
  rw [Finpartition.parts_inf, Finset.mem_erase]
  constructor
  · rintro ⟨nonempty, img⟩
    obtain ⟨⟨left, right⟩, listed, exactPart⟩ := Finset.mem_image.mp img
    have both := Finset.mem_product.mp listed
    exact ⟨Finset.nonempty_iff_ne_empty.mpr nonempty, left, both.1, right, both.2, exactPart⟩
  · rintro ⟨nonempty, left, inP, right, inQ, exactPart⟩
    exact ⟨nonempty.ne_empty, Finset.mem_image.mpr ⟨(left, right),
      Finset.mem_product.mpr ⟨inP, inQ⟩, exactPart⟩⟩

/-- Pick the coordinates of the supplied event witness for the block
containing that coordinate. -/
def recombine (p : Finpartition active) (witness : ↥p.parts → Row active Value) :
    Row active Value :=
  fun i => witness ⟨p.part i.val, p.part_mem.mpr i.property⟩ i

theorem recombine_keeps_event {p : Finpartition active} (cartesian : Cartesian event p)
    (witness : ↥p.parts → Row active Value) (inEvent : ∀ block, event (witness block)) :
    event (recombine p witness) := by
  apply (cartesian _).mpr
  intro block member
  let label : ↥p.parts := ⟨block, member⟩
  refine ⟨witness label, inEvent label, ?_⟩
  intro coordinate inBlock
  have blockIs : (⟨p.part coordinate.val, p.part_mem.mpr coordinate.property⟩ : ↥p.parts) = label :=
    Subtype.ext (p.part_eq_of_mem member inBlock)
  exact congrArg (fun i => witness i coordinate) blockIs

theorem cartesian_coarsening {p q : Finpartition active} (hp : Cartesian event p) (finer : p ≤ q) :
    Cartesian event q := by
  intro row
  constructor
  · intro belongs block _
    exact ⟨row, belongs, fun _ _ => rfl⟩
  · intro assembled
    apply (hp row).mpr
    intro small mem
    obtain ⟨large, inQ, within⟩ := finer mem
    obtain ⟨original, inEvent, agrees⟩ := assembled large inQ
    exact ⟨original, inEvent, fun coordinate listed => agrees coordinate (within listed)⟩

/-- To fill a left block, take one event witness per right block matching
the requested intersection. Recombine these witnesses along the right
partition, then recombine the resulting tuples along the left partition. -/
theorem cartesian_meet (nonempty : ∃ seed, event seed) {p q : Finpartition active}
    (leftCartesian : Cartesian event p) (rightCartesian : Cartesian event q) :
    Cartesian event (p ⊓ q) := by
  classical
  obtain ⟨seed, seedInEvent⟩ := nonempty
  intro row
  constructor
  · intro belongs block _
    exact ⟨row, belongs, fun _ _ => rfl⟩
  · intro witnessOnIntersection
    apply (leftCartesian row).mpr
    intro left inLeft
    have witnesses (right : ↥q.parts) :
        ∃ original, event original ∧ AgreesOn (left ∩ right.val) row original := by
      by_cases intersection : (left ∩ right.val).Nonempty
      · exact witnessOnIntersection _ ((meet_part_iff p q _).mpr
          ⟨intersection, left, inLeft, right.val, right.property, rfl⟩)
      · exact ⟨seed, seedInEvent, fun coordinate member => (intersection ⟨coordinate.val, member⟩).elim⟩
    let chosen : ↥q.parts → Row active Value := fun right => Classical.choose (witnesses right)
    have chosenCorrect (right : ↥q.parts) :
        event (chosen right) ∧ AgreesOn (left ∩ right.val) row (chosen right) :=
      Classical.choose_spec (witnesses right)
    let blockOf (coordinate : ↥active) : ↥q.parts :=
      ⟨q.part coordinate.val, q.part_mem.mpr coordinate.property⟩
    let assembled := recombine q chosen
    have assembledInEvent : event assembled :=
      recombine_keeps_event rightCartesian chosen (fun block => (chosenCorrect block).1)
    refine ⟨assembled, assembledInEvent, ?_⟩
    intro coordinate member
    exact (chosenCorrect (blockOf coordinate)).2 coordinate
      (Finset.mem_inter.mpr ⟨member, q.mem_part coordinate.property⟩)

private theorem cartesian_top (nonempty : ∃ seed, event seed) :
    Cartesian event (⊤ : Finpartition active) := by
  classical
  obtain ⟨seed, seedInEvent⟩ := nonempty
  intro row
  constructor
  · intro belongs block _
    exact ⟨row, belongs, fun _ _ => rfl⟩
  · intro blockWitnesses
    by_cases noCoordinates : active = ∅
    · have same : row = seed := by
        funext coordinate
        exact (Finset.notMem_empty coordinate.val (noCoordinates ▸ coordinate.property)).elim
      exact same.symm ▸ seedInEvent
    · have wholeBlock : active ∈ (⊤ : Finpartition active).parts := by
        change active ∈ (if empty : active = ⊥ then (Finpartition.empty (Finset Index)).copy empty.symm
          else Finpartition.indiscrete empty).parts
        have nonBot : active ≠ (⊥ : Finset Index) := noCoordinates
        rw [dite_eq_right nonBot]
        simp [Finpartition.indiscrete]
      obtain ⟨original, belongs, sameOn⟩ := blockWitnesses active wholeBlock
      have same : row = original := funext fun coordinate => sameOn coordinate coordinate.property
      exact same.symm ▸ belongs

private theorem cartesian_inf (nonempty : ∃ seed, event seed)
    (partitions : Finset (Finpartition active)) (each : ∀ p ∈ partitions, Cartesian event p) :
    Cartesian event (partitions.inf id) := by
  classical
  induction partitions using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact cartesian_top nonempty
  | @insert head rest absent ih =>
    rw [Finset.inf_insert]
    exact cartesian_meet nonempty (each head (Finset.mem_insert_self head rest))
      (ih (fun p hp => each p (Finset.mem_insert_of_mem hp)))

/-- The finite meet of all Cartesian decompositions is itself Cartesian
and refines all of them. This is the unique finest partition. -/
theorem unique_finest_cartesian (nonempty : ∃ seed, event seed) :
    ∃! finest : Finpartition active, Cartesian event finest ∧
      ∀ p, Cartesian event p → finest ≤ p := by
  classical
  let valid : Finset (Finpartition active) := Finset.univ.filter (Cartesian event)
  have member (p : Finpartition active) : p ∈ valid ↔ Cartesian event p :=
    by simp [valid]
  let finest := valid.inf id
  have finestCartesian : Cartesian event finest :=
    cartesian_inf nonempty valid (fun p hp => (member p).mp hp)
  have finerThan (p : Finpartition active) (cartesian : Cartesian event p) : finest ≤ p :=
    Finset.inf_le ((member p).mpr cartesian)
  refine ⟨finest, ⟨finestCartesian, finerThan⟩, ?_⟩
  intro other h
  exact le_antisymm (h.2 finest finestCartesian) (finerThan other h.1)

#print axioms meet_part_iff
#print axioms recombine_keeps_event
#print axioms cartesian_coarsening
#print axioms cartesian_meet
#print axioms unique_finest_cartesian

end CtfLean.CartesianPartitions
