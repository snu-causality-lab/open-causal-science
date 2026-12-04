module
public import Std

/-! Preserving unshielded colliders when completing the circle marks.
For the unrestricted circles on both ends of an edge, the component
orientation must have no unshielded collider. The cross-component
restrictions below are the relevant consequences of R1 and R7. -/

namespace OpenCausalScience.Papers.Zhang2008OrientationRules.CompletionColliders

@[expose] public section

variable {V : Type}

def completedMark (marks : V → V → Option Bool) (circleMark : V → V → Bool)
    (atVertex across : V) : Bool :=
  match marks atVertex across with
  | some known => known
  | none => match marks across atVertex with
    | some far => !far
    | none => circleMark atVertex across

private theorem origin_of_new_head (marks : V → V → Option Bool) (circleMark : V → V → Bool)
    (u v : V) (head : completedMark marks circleMark u v = true) :
    marks u v = some true ∨ (marks u v = none ∧ (marks v u = some false ∨ marks v u = none)) := by
  cases near : marks u v with
  | none =>
    cases far : marks v u with
    | none => simp
    | some fixed => cases fixed <;> simp_all [completedMark]
  | some fixed => cases fixed <;> simp_all [completedMark]

/-- On an unshielded triple, R1 and R7 rule out a new head next to
a fixed head or a head from a tail–circle connector. The remaining
case uses two circle–circle edges in the same component. -/
theorem unshielded_collider_iff (adj : V → V → Prop)
    (marks : V → V → Option Bool) (circleMark : V → V → Bool)
    (r1 : ∀ a b c, adj b a → adj b c → ¬ adj a c →
      marks b a = some true → marks b c ≠ none)
    (r7 : ∀ a b c, adj b a → adj b c → ¬ adj a c →
      marks a b = some false → marks b a = none → marks b c ≠ none)
    (sameSkeleton : ∀ a c, adj a c → adj c a)
    (component : ∀ a b c, adj b a → adj b c → ¬ adj a c →
      marks b a = none → marks a b = none → marks b c = none → marks c b = none →
      ¬ (circleMark b a = true ∧ circleMark b c = true))
    (a b c : V) (left : adj b a) (right : adj b c) (apart : ¬ adj a c) :
    (completedMark marks circleMark b a = true ∧ completedMark marks circleMark b c = true) ↔
      (marks b a = some true ∧ marks b c = some true) := by
  constructor
  · rintro ⟨first, second⟩
    have apartRev : ¬ adj c a := fun edge => apart (sameSkeleton c a edge)
    rcases origin_of_new_head marks circleMark b a first with firstKnown | ⟨firstOpen, firstFar⟩
    · rcases origin_of_new_head marks circleMark b c second with secondKnown | ⟨secondOpen, _⟩
      · exact ⟨firstKnown, secondKnown⟩
      · exact (r1 a b c left right apart firstKnown secondOpen).elim
    · rcases origin_of_new_head marks circleMark b c second with secondKnown | ⟨secondOpen, secondFar⟩
      · exact (r1 c b a right left apartRev secondKnown firstOpen).elim
      · rcases firstFar with firstTail | firstCircle
        · exact (r7 a b c left right apart firstTail firstOpen secondOpen).elim
        · rcases secondFar with secondTail | secondCircle
          · exact (r7 c b a right left apartRev secondTail secondOpen firstOpen).elim
          · exact (component a b c left right apart firstOpen firstCircle secondOpen secondCircle
              ⟨by simpa [completedMark, firstOpen, firstCircle] using first,
                by simpa [completedMark, secondOpen, secondCircle] using second⟩).elim
  · rintro ⟨first, second⟩
    simp [completedMark, first, second]

end
end OpenCausalScience.Papers.Zhang2008OrientationRules.CompletionColliders
