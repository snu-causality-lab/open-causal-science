module
public import OpenCausalScience.Papers.PerkovicEtAl2018.DAGAdjustment
public import OpenCausalScience.Probability.FiniteMass

/-! # A two-vertex Parent-AID replay

Henckel, Würtzen and Weichwald (UAI 2024), Example 2, Algorithm 1,
Definition 5 and Appendix D.4.1, https://proceedings.mlr.press/v244/henckel24a.html.
The truth is `Y → X` and the guessed DAG is empty. The replay uses the
existing DAG adjustment and d-separation operations. A positive binary
model witnesses failure of the resulting empty-adjustment formula.
-/

namespace OpenCausalScience.Papers.HenckelEtAl2024.ParentAID

open OpenCausalScience.Papers.PerkovicEtAl2018.DAGAdjustment
open OpenCausalScience.Probability.FiniteMass (mass)

@[expose] public section

def x : Fin 2 := 0

def y : Fin 2 := 1

def truth : DAG 2 where
  edge source target := source == y && target == x
  rank vertex := if vertex == y then 0 else 1
  edge_increases := by decide

def emptyGuess : DAG 2 where
  edge _ _ := false
  rank _ := 0
  edge_increases := by simp

inductive ParentFormula (n : Nat)
  | marginal
  | adjust (covariates : List (Fin n))
  deriving DecidableEq

/-- Example 2, for distinct treatment and outcome vertices in a DAG. -/
def parentFormula (guess : DAG n) (treatment outcome : Fin n) : ParentFormula n :=
  if guess.edge outcome treatment then .marginal
  else .adjust ((List.finRange n).filter (fun p => guess.edge p treatment))

/-- The DAG branches of Algorithm 1 on distinct treatment and outcome vertices. -/
def formulaIncorrect (actual : DAG n) (treatment outcome : Fin n) :
    ParentFormula n → Bool
  | .marginal => reaches actual treatment outcome
  | .adjust covariates =>
    let isTreatment := fun z => z == treatment
    let isOutcome := fun z => z == outcome
    covariates.any (forbiddenFromFirst actual isTreatment isOutcome) ||
      (properBackDoor actual isTreatment isOutcome).dSeparated treatment outcome covariates !=
        some true

/-- Definition 5 sums over ordered distinct treatment and outcome pairs. -/
def failingPairs (actual guess : DAG n) : List (Fin n × Fin n) :=
  ((List.finRange n).flatMap fun treatment =>
    ((List.finRange n).filter (· != treatment)).map (treatment, ·)).filter
      (fun (treatment, outcome) =>
        formulaIncorrect actual treatment outcome (parentFormula guess treatment outcome))

/-- The empty guess uses empty adjustment in both directions. Only the
ordered query `X → Y` fails because the arrow `Y → X` stays in its
proper back-door graph and is unblocked. -/
theorem empty_guess_parent_aid :
    parentFormula emptyGuess x y = .adjust [] ∧
      parentFormula emptyGuess y x = .adjust [] ∧
      (properBackDoor truth (· == x) (· == y)).dSeparated x y [] = some false ∧
      (properBackDoor truth (· == y) (· == x)).dSeparated y x [] = some true ∧
      failingPairs truth emptyGuess = [(x, y)] ∧
      (failingPairs truth emptyGuess).length = 1 := by
  decide

def cells : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

/-- The root law of Y. -/
def yMass (_ : Bool) : Rat := 1 / 2

/-- The conditional law of X given Y. -/
def xGivenY (outcome treatment : Bool) : Rat :=
  if treatment == outcome then 3 / 4 else 1 / 4

/-- Observational mass from the factorization for `Y → X`. -/
def observeWeight (cell : Bool × Bool) : Rat :=
  yMass cell.1 * xGivenY cell.1 cell.2

/-- Intervening on X truncates its factor and fixes X at the assigned value. -/
def doXWeight (assigned : Bool) (cell : Bool × Bool) : Rat :=
  if cell.2 == assigned then yMass cell.1 else 0

/-- In this positive two-vertex law the guessed conditional differs from
the intervention. The observational treatment denominator is one half. -/
theorem positive_binary_witness :
    (∀ cell ∈ cells, 0 < observeWeight cell) ∧
      (∀ outcome : Bool, xGivenY outcome false + xGivenY outcome true = 1) ∧
      mass cells observeWeight (fun _ => true) = 1 ∧
      mass cells (doXWeight true) (fun _ => true) = 1 ∧
      mass cells observeWeight Prod.snd = 1 / 2 ∧
      mass cells observeWeight (fun cell => cell.1 && cell.2) /
        mass cells observeWeight Prod.snd = 3 / 4 ∧
      mass cells (doXWeight true) Prod.fst = 1 / 2 := by
  constructor
  · rintro ⟨outcome, treatment⟩ _
    cases outcome <;> cases treatment <;> decide +kernel
  · decide +kernel

end

end OpenCausalScience.Papers.HenckelEtAl2024.ParentAID
