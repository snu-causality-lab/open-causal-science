module
public import OpenCausalScience.Graph.MixedSeparatorChecks

/-! # Feasibility-pruned separator enumeration

ListSep branches on the next optional vertex. Each subtree represents a
disjoint interval between the included and still available vertices.
The graph feasibility test can reject a subtree without visiting its leaves.
See van der Zander, Liśkiewicz and Textor (2019), https://arxiv.org/abs/1803.00116.
-/

namespace OpenCausalScience.MixedGraph.SeparatorEnumeration

@[expose] public section

variable {n : Nat}

abbrev Mask (n : Nat) := Fin n → Bool

def IncludedIn (lower upper : Mask n) : Prop :=
  ∀ v, lower v = true → upper v = true

def InInterval (lower upper candidate : Mask n) : Prop :=
  IncludedIn lower candidate ∧ IncludedIn candidate upper

def insertVertex (lower : Mask n) (a : Fin n) : Mask n :=
  fun v => if v = a then true else lower v

def exclude (upper : Mask n) (a : Fin n) : Mask n :=
  fun v => if v = a then false else upper v

def search (possible : Mask n → Mask n → Bool) (accept : Mask n → Bool) :
    List (Fin n) → Mask n → Mask n → List (Mask n)
  | [], lower, upper => if possible lower upper && accept lower then [lower] else []
  | v :: remaining, lower, upper =>
    if possible lower upper then
      search possible accept remaining (insertVertex lower v) upper ++
        search possible accept remaining lower (exclude upper v)
    else []

private def OptionalExact (remaining : List (Fin n)) (lower upper : Mask n) : Prop :=
  ∀ v, v ∈ remaining ↔ lower v = false ∧ upper v = true

private theorem include_subset {lower upper : Mask n} {v : Fin n}
    (subset : IncludedIn lower upper) (available : upper v = true) :
    IncludedIn (insertVertex lower v) upper := by
  intro w chosen
  by_cases same : w = v
  · exact same.symm ▸ available
  · exact subset w (by simpa [insertVertex, same] using chosen)

private theorem subset_exclude {lower upper : Mask n} {v : Fin n}
    (subset : IncludedIn lower upper) (optional : lower v = false) :
    IncludedIn lower (exclude upper v) := by
  intro w chosen
  by_cases same : w = v
  · subst w
    simp [optional] at chosen
  · simpa [exclude, same] using subset w chosen

private theorem exclude_subset (upper : Mask n) (v : Fin n) :
    IncludedIn (exclude upper v) upper := by
  intro w chosen
  by_cases same : w = v <;> simp [exclude, same] at chosen
  exact chosen

private theorem exact_include {lower upper : Mask n} {v : Fin n} {remaining : List (Fin n)}
    (exact : OptionalExact (v :: remaining) lower upper) (fresh : v ∉ remaining) :
    OptionalExact remaining (insertVertex lower v) upper := by
  intro w
  by_cases same : w = v
  · subst w
    simp [insertVertex, fresh]
  · simpa [insertVertex, same] using exact w

private theorem exact_exclude {lower upper : Mask n} {v : Fin n} {remaining : List (Fin n)}
    (exact : OptionalExact (v :: remaining) lower upper) (fresh : v ∉ remaining) :
    OptionalExact remaining lower (exclude upper v) := by
  intro w
  by_cases same : w = v
  · subst w
    simp [exclude, fresh]
  · simpa [exclude, same] using exact w

private theorem include_interval {lower upper candidate : Mask n} {v : Fin n} :
    InInterval (insertVertex lower v) upper candidate ↔
      InInterval lower upper candidate ∧ candidate v = true := by
  constructor
  · intro ⟨inside, outside⟩
    refine ⟨⟨fun w h => inside w ?_, outside⟩, inside v (by simp [insertVertex])⟩
    by_cases same : w = v <;> simp [insertVertex, same, h]
  · rintro ⟨⟨inside, outside⟩, selected⟩
    exact ⟨include_subset inside selected, outside⟩

private theorem exclude_interval {lower upper candidate : Mask n} {v : Fin n} :
    InInterval lower (exclude upper v) candidate ↔
      InInterval lower upper candidate ∧ candidate v = false := by
  constructor
  · intro ⟨inside, outside⟩
    refine ⟨⟨inside, fun w h => exclude_subset upper v w (outside w h)⟩, ?_⟩
    apply Bool.eq_false_iff.mpr
    intro chosen
    simpa [exclude] using outside v chosen
  · rintro ⟨⟨inside, outside⟩, omitted⟩
    exact ⟨inside, subset_exclude outside omitted⟩

private theorem empty_interval {lower upper candidate : Mask n}
    (exact : OptionalExact [] lower upper) (bounds : InInterval lower upper candidate) :
    candidate = lower := by
  funext v
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun chosen => ?_, bounds.1 v⟩
  cases hl : lower v with
  | true => rfl
  | false => exact (List.not_mem_nil ((exact v).mpr ⟨hl, bounds.2 v chosen⟩)).elim

/-- The include/exclude search restricted by an exact feasibility test
lists every accepted candidate in the initial interval exactly once. -/
private theorem search_correct (possible : Mask n → Mask n → Bool) (accept : Mask n → Bool)
    (valid : Mask n → Prop) (ambient : Mask n)
    (oracle : ∀ lower upper, IncludedIn lower upper → IncludedIn upper ambient →
      (possible lower upper = true ↔ ∃ candidate, InInterval lower upper candidate ∧ valid candidate))
    (remaining : List (Fin n)) (lower upper : Mask n)
    (consistent : IncludedIn lower upper) (inAmbient : IncludedIn upper ambient)
    (noRepeats : remaining.Nodup) (exact : OptionalExact remaining lower upper) :
    let output := search possible accept remaining lower upper
    output.Nodup ∧
      ∀ candidate, candidate ∈ output ↔
        InInterval lower upper candidate ∧ valid candidate ∧ accept candidate = true := by
  induction remaining generalizing lower upper with
  | nil =>
    dsimp only [search]
    have lowerIn : InInterval lower upper lower := ⟨fun _ h => h, consistent⟩
    by_cases accepted : (possible lower upper && accept lower) = true
    · rw [ite_eq_left accepted]
      have checks := Bool.and_eq_true_iff.mp accepted
      obtain ⟨witness, bounds, correct⟩ := (oracle lower upper consistent inAmbient).mp checks.1
      have lowerValid : valid lower := empty_interval exact bounds ▸ correct
      refine ⟨by simp, ?_⟩
      intro candidate
      constructor
      · intro mem
        have equal := List.mem_singleton.mp mem
        exact equal.symm ▸ ⟨lowerIn, lowerValid, checks.2⟩
      · rintro ⟨bounds, _, _⟩
        exact List.mem_singleton.mpr (empty_interval exact bounds)
    · rw [ite_eq_right accepted]
      refine ⟨by simp, ?_⟩
      intro candidate
      refine ⟨fun h => False.elim (List.not_mem_nil h), ?_⟩
      rintro ⟨bounds, correct, h⟩
      have isPossible := (oracle lower upper consistent inAmbient).mpr ⟨candidate, bounds, correct⟩
      have isAccepted : accept lower = true := empty_interval exact bounds ▸ h
      exact (accepted (Bool.and_eq_true_iff.mpr ⟨isPossible, isAccepted⟩)).elim
  | cons v remaining ih =>
    obtain ⟨fresh, remainingUnique⟩ := List.nodup_cons.mp noRepeats
    obtain ⟨optional, available⟩ := (exact v).mp List.mem_cons_self
    have includeFacts := ih (insertVertex lower v) upper (include_subset consistent available)
      inAmbient remainingUnique (exact_include exact fresh)
    have excludeFacts := ih lower (exclude upper v) (subset_exclude consistent optional)
      (fun w h => inAmbient w (exclude_subset upper v w h)) remainingUnique (exact_exclude exact fresh)
    dsimp only
    rw [search]
    cases hp : possible lower upper with
    | false =>
      simp only [Bool.false_eq_true, ite_false, List.nodup_nil, true_and]
      intro candidate
      refine ⟨fun h => False.elim (List.not_mem_nil h), ?_⟩
      rintro ⟨bounds, correct, _⟩
      have existsCandidate := (oracle lower upper consistent inAmbient).mpr ⟨candidate, bounds, correct⟩
      simp [hp] at existsCandidate
    | true =>
      simp only [ite_true, List.nodup_append, List.mem_append]
      refine ⟨⟨includeFacts.1, excludeFacts.1, ?_⟩, ?_⟩
      · intro a left b right eq
        subst b
        have selected := (include_interval.mp ((includeFacts.2 a).mp left).1).2
        have omitted := (exclude_interval.mp ((excludeFacts.2 a).mp right).1).2
        simp [selected] at omitted
      · intro candidate
        rw [includeFacts.2 candidate, excludeFacts.2 candidate, include_interval, exclude_interval]
        constructor
        · rintro (⟨⟨bounds, _⟩, rest⟩ | ⟨⟨bounds, _⟩, rest⟩) <;> exact ⟨bounds, rest⟩
        · rintro ⟨bounds, rest⟩
          cases candidate v
          · exact .inr ⟨⟨bounds, rfl⟩, rest⟩
          · exact .inl ⟨⟨bounds, rfl⟩, rest⟩

def optionalVertices (lower upper : Mask n) : List (Fin n) :=
  (List.finRange n).filter fun v => !lower v && upper v

def listMSeparators (G : MixedGraph n) (X Y I R : Mask n) (minimal : Bool) :
    List (Mask n) :=
  search (fun lower upper => (G.findMSeparator X Y lower upper).isSome)
    (fun candidate => !minimal || G.mSeparatorIsMinimal X Y I candidate)
    (optionalVertices I R) I R

private theorem m_separator_is_minimal_with_allowed (G : MixedGraph n)
    {X Y I R Z : Mask n} (separator : G.IsMSeparator X Y I R Z)
    (disjoint : ∀ v, X v = true → Y v = false)
    (allowedLeft : ∀ v, R v = true → X v = false)
    (allowedRight : ∀ v, R v = true → Y v = false) :
    G.mSeparatorIsMinimal X Y I Z = true ↔ G.IsMinimalMSeparator X Y I R Z := by
  have outsideLeft (v : Fin n) (hx : X v = true) : Z v = false :=
    Bool.eq_false_iff.mpr fun hz => Bool.eq_false_iff.mp (allowedLeft v (separator.2.1 v hz)) hx
  have outsideRight (v : Fin n) (hy : Y v = true) : Z v = false :=
    Bool.eq_false_iff.mpr fun hz => Bool.eq_false_iff.mp (allowedRight v (separator.2.1 v hz)) hy
  rw [G.m_separator_is_minimal_correct X Y I Z disjoint outsideLeft outsideRight]
  constructor
  · intro minimal
    refine ⟨separator, fun W sep subset => minimal.2 W ⟨sep.1, ?_, sep.2.2⟩ subset⟩
    intro v hv
    simp [allowedLeft v (sep.2.1 v hv), allowedRight v (sep.2.1 v hv)]
  · intro minimal
    refine ⟨⟨separator.1, ?_, separator.2.2⟩, ?_⟩
    · intro v hv
      simp [allowedLeft v (separator.2.1 v hv), allowedRight v (separator.2.1 v hv)]
    · intro W sep subset
      exact minimal.2 W ⟨sep.1, fun v h => separator.2.1 v (subset v h), sep.2.2⟩ subset

/-- For legal bounds, the unbudgeted reference search has no duplicate
outputs and lists exactly the constrained separators. With minimal enabled
it lists exactly the separators minimal relative to the original required set. -/
theorem list_m_separators_correct (G : MixedGraph n) (X Y I R : Mask n) (minimal : Bool)
    (disjoint : ∀ v, X v = true → Y v = false)
    (requiredAllowed : IncludedIn I R)
    (allowedLeft : ∀ v, R v = true → X v = false)
    (allowedRight : ∀ v, R v = true → Y v = false) :
    let output := listMSeparators G X Y I R minimal
    output.Nodup ∧ ∀ Z, Z ∈ output ↔
      G.IsMSeparator X Y I R Z ∧ (minimal = true → G.IsMinimalMSeparator X Y I R Z) := by
  have oracle (lower upper : Mask n) (subset : IncludedIn lower upper)
      (inAmbient : IncludedIn upper R) :
      (G.findMSeparator X Y lower upper).isSome = true ↔
        ∃ Z, InInterval lower upper Z ∧ ¬ G.WalkConnected X Y Z := by
    have correct := G.find_m_separator_correct X Y lower upper disjoint subset
      (fun v hv => allowedLeft v (inAmbient v hv)) (fun v hv => allowedRight v (inAmbient v hv))
    cases output : G.findMSeparator X Y lower upper with
    | none =>
      rw [output] at correct
      exact ⟨fun h => by contradiction, fun ⟨Z, ⟨low, high⟩, sep⟩ =>
        (correct ⟨Z, low, high, sep⟩).elim⟩
    | some witness =>
      rw [output] at correct
      exact ⟨fun _ => ⟨witness, ⟨correct.1, correct.2.1⟩, correct.2.2⟩, fun _ => rfl⟩
  have optionalExact : OptionalExact (optionalVertices I R) I R := by
    intro v
    simp [optionalVertices, List.mem_finRange]
  have result := search_correct (fun lower upper => (G.findMSeparator X Y lower upper).isSome)
    (fun candidate => !minimal || G.mSeparatorIsMinimal X Y I candidate)
    (fun candidate => ¬ G.WalkConnected X Y candidate) R oracle (optionalVertices I R)
    I R requiredAllowed (fun _ h => h) ((List.nodup_finRange n).filter _) optionalExact
  refine ⟨result.1, ?_⟩
  intro Z
  change Z ∈ search _ _ _ I R ↔ _
  rw [result.2 Z]
  constructor
  · rintro ⟨⟨lower, upper⟩, separated, accepted⟩
    have sep : G.IsMSeparator X Y I R Z := ⟨lower, upper, separated⟩
    refine ⟨sep, fun enabled => (m_separator_is_minimal_with_allowed G sep disjoint
      allowedLeft allowedRight).mp ?_⟩
    simpa [enabled] using accepted
  · rintro ⟨sep, minimalWhenEnabled⟩
    refine ⟨⟨sep.1, sep.2.1⟩, sep.2.2, ?_⟩
    cases enabled : minimal
    · rfl
    · simpa [enabled] using (m_separator_is_minimal_with_allowed G sep disjoint
        allowedLeft allowedRight).mpr (minimalWhenEnabled enabled)

end
end OpenCausalScience.MixedGraph.SeparatorEnumeration
