module

public import Init.Data.List.FinRange

/-! The three-vertex path queries in Bello and Honorio (2018), Figure 2 and §3.1.
https://proceedings.neurips.cc/paper/2018/file/a0b45d1bb84fe1bedbb8449764c4d5d5-Paper.pdf#page=4
-/

namespace OpenCausalScience.Papers.BelloHonorio2018.PathQueries

@[expose] public section

abbrev Query := Fin 3 → Fin 3 → Bool

def orderedQuery (ab ac bc : Bool) : Query := fun u v =>
  (u == 0 && v == 1 && ab) || (u == 0 && v == 2 && ac) || (u == 1 && v == 2 && bc)

def hasTwoStepPath (query : Query) (u v : Fin 3) : Bool :=
  (List.finRange 3).any fun middle => query u middle && query middle v

/-- Any strict directed path in a graph respecting this three-vertex order
has length at most two. -/
def reachable (query : Query) (u v : Fin 3) : Bool :=
  query u v || hasTwoStepPath query u v

def reduce (query : Query) : Query := fun u v =>
  query u v && !(hasTwoStepPath query u v)

theorem reduction_preserves_reachability (ab ac bc : Bool) :
    ∀ u v, reachable (reduce (orderedQuery ab ac bc)) u v =
      reachable (orderedQuery ab ac bc) u v := by
  cases ab <;> cases ac <;> cases bc <;> decide

theorem reduction_leaves_no_two_step_alternative (ab ac bc : Bool) :
    ∀ u v, reduce (orderedQuery ab ac bc) u v = true →
      hasTwoStepPath (reduce (orderedQuery ab ac bc)) u v = false := by
  cases ab <;> cases ac <;> cases bc <;> decide

/-- In Figure 2 both possible positive-answer lists yield the chain. -/
theorem chain_reduces (reportsShortcut : Bool) :
    ∀ u v, reduce (orderedQuery true reportsShortcut true) u v =
      orderedQuery true false true u v := by
  cases reportsShortcut <;> decide

theorem figure2_reachability_agrees :
    ∀ u v, reachable (orderedQuery true true true) u v =
      reachable (orderedQuery true false true) u v := by decide

end

end OpenCausalScience.Papers.BelloHonorio2018.PathQueries
