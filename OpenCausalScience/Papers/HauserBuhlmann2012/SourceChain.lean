module
public import Std

/-! Hauser and Bühlmann (2012), §3.4. Orient a path from left to right
with Boolean true. Two consecutive directions true,false give a collider. -/

namespace OpenCausalScience.Papers.HauserBuhlmann2012.SourceChain

@[expose] public section

/-- The next arrow must point forward when the preceding arrow points
forward, so an unshielded collider cannot be formed. -/
def ColliderFree : Bool → List Bool → Prop
  | _, [] => True
  | previous, next :: rest => (previous = true → next = true) ∧ ColliderFree next rest

theorem forward_chain_unique (rest : List Bool) (h : ColliderFree true rest) :
    rest = List.replicate rest.length true := by
  induction rest with
  | nil => rfl
  | cons next tail ih =>
    obtain ⟨noCollider, remainder⟩ := h
    have forward := noCollider rfl
    subst next
    change true :: tail = true :: List.replicate tail.length true
    exact congrArg (true :: ·) (ih remainder)

/-- The first edge survives the intervention at the left endpoint exactly
when it points out of that endpoint. The observed collider-free skeleton
then forces all edges to agree with the forward chain. -/
theorem no_other_chain_after_left_endpoint_intervention (first : Bool) (rest : List Bool)
    (edgeSurvives : first = true) (noColliders : ColliderFree first rest) :
    first :: rest = List.replicate (rest.length + 1) true := by
  subst first
  simp only [List.replicate_succ]
  exact congrArg (true :: ·) (forward_chain_unique rest noColliders)

end
end OpenCausalScience.Papers.HauserBuhlmann2012.SourceChain
