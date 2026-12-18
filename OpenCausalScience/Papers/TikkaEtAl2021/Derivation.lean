module
public import OpenCausalScience.Graph.MixedSeparationExecutable
public import OpenCausalScience.Identification.SourceKernel

/-! # Checking input-kernel derivations

Tikka, Hyttinen and Karvanen (2021), Table 2 and Theorem 2. The steps
below cover Rules 1−, 2+, 4, 5 and 6+. A semantics validating those local
rules also validates every derivation built from supplied inputs.
https://doi.org/10.18637/jss.v099.i05
-/

namespace OpenCausalScience.Papers.TikkaEtAl2021.Derivation

open Identification (SourceKernel)

@[expose] public section

variable {n : Nat}

def union (a b : Fin n → Bool) (v : Fin n) : Bool := a v || b v
def diff (a b : Fin n → Bool) (v : Fin n) : Bool := a v && !b v
def nonempty (variables : Fin n → Bool) : Bool := (List.finRange n).any variables

/-- Cut arrowheads at the existing actions and tails at exchanged vertices. -/
def surgery (G : MixedGraph n) (actions exchange : Fin n → Bool) : MixedGraph n where
  edge u a v b := G.edge u a v b &&
    !(if a then actions u else exchange u) && !(if b then actions v else exchange v)
  symmetric u a v b := by
    rw [G.symmetric u a v b]
    simp [Bool.and_left_comm, Bool.and_comm]
  loop_free u a b := by simp [G.loop_free]
  no_arrow_of_undirected := by
    intro u v w mark h
    have original : G.edge u false v false = true :=
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    simp [G.no_arrow_of_undirected original]

inductive Operation
  | marginalize | condition | dropObservations | observationToAction
  deriving DecidableEq

def apply (G : MixedGraph n) (source : SourceKernel n) (selected : Fin n → Bool)
    (operation : Operation) : Option (SourceKernel n) :=
  if !nonempty selected then none else
  let remains := diff source.outcomes selected
  let conditions := diff source.conditioned selected
  match operation with
  | .marginalize =>
    if SourceKernel.inside selected source.outcomes && nonempty remains then
      some { source with outcomes := remains }
    else none
  | .condition =>
    if SourceKernel.inside selected source.outcomes && nonempty remains then
      some { source with outcomes := remains, conditioned := union source.conditioned selected }
    else none
  | .dropObservations | .observationToAction =>
    let exchange := if operation = .observationToAction then selected else fun _ => false
    if SourceKernel.inside selected source.conditioned &&
        (surgery G source.interventions exchange).mSeparated
          source.outcomes selected (union source.interventions conditions) then
      some { source with
        conditioned := conditions
        interventions := if operation = .observationToAction then
          union source.interventions selected else source.interventions }
    else none

def same (first second : Fin n → Bool) : Bool :=
  (List.finRange n).all fun v => first v == second v

def chain (first second : SourceKernel n) : Option (SourceKernel n) :=
  let conditions := diff first.conditioned second.outcomes
  if nonempty second.outcomes && SourceKernel.inside second.outcomes first.conditioned &&
      same second.interventions first.interventions && same second.conditioned conditions then
    some { first with outcomes := union first.outcomes second.outcomes, conditioned := conditions }
  else none

inductive Derives (G : MixedGraph n) (inputs : List (SourceKernel n)) :
    SourceKernel n → Prop where
  | input {source} : source ∈ inputs → Derives G inputs source
  | unary {source target selected operation} :
      Derives G inputs source → apply G source selected operation = some target →
      Derives G inputs target
  | binary {first second target} : Derives G inputs first → Derives G inputs second →
      chain first second = some target → Derives G inputs target

/-- Compositional soundness. The model's validity predicate includes
support for its conditionals. Its two premises provide the local
probability and graphical do-calculus implications. -/
theorem derivation_sound {G : MixedGraph n} {inputs : List (SourceKernel n)}
    {target : SourceKernel n} (proof : Derives G inputs target)
    (valid : SourceKernel n → Prop) (sourceValid : ∀ p ∈ inputs, valid p)
    (unary : ∀ p q s r, valid p → apply G p s r = some q → valid q)
    (binary : ∀ p q r, valid p → valid q → chain p q = some r → valid r) :
    valid target := by
  induction proof with
  | input member => exact sourceValid _ member
  | unary _ step ih => exact unary _ _ _ _ ih step
  | binary _ _ step first second => exact binary _ _ _ first second step

end
end OpenCausalScience.Papers.TikkaEtAl2021.Derivation
