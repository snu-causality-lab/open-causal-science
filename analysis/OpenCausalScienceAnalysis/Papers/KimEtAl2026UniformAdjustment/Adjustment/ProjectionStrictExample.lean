import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.ProjectionValidity

/-!
The four-vertex example in Appendix B.1 of arXiv:2612.33308v1 shows that
latent projection can shrink the observed forbidden set. The same graph shows
that deleting proper back-door edges and projecting latent vertices can give
different graphs when performed in opposite orders.
-/
namespace NPAdjustment.ProjectionStrictExample

open CtfLean.BowDownward CtfLean.MSeparation
open NPAdjustment.RestrictedBackdoorProjection NPAdjustment.ProjectionForbiddenWitness
open NPAdjustment.ProjectionValidity NPAdjustment.OrdinaryProjectionAdapter

inductive Vertex
  | treatment | hidden | outcome | alternate
  deriving DecidableEq

open Vertex

def edge : Rel Vertex
  | treatment, hidden | hidden, outcome | hidden, alternate => True
  | _, _ => False

def rank : Vertex → Nat
  | treatment => 0
  | hidden => 1
  | outcome | alternate => 2

def observed (v : Vertex) : Prop := v ≠ hidden

theorem ranked {x z : Vertex} (step : edge x z) : rank x < rank z := by
  cases x <;> cases z <;> simp_all [edge, rank]

private theorem unequal_of_sink {r : Rel Vertex} {x z : Vertex}
    (sink : ∀ w, ¬ r x w) (path : Ancestor r x z) : x = z := by
  induction path with
  | refl => rfl
  | tail _ step ih => exact (sink _ (ih.symm ▸ step)).elim

private theorem projected_sink_outcome (v : Vertex) :
    ¬ ProjDirected edge observed outcome v := by
  rintro ⟨_, _, cursor, first, _⟩
  cases cursor <;> exact first

private theorem projected_sink_alternate (v : Vertex) :
    ¬ ProjDirected edge observed alternate v := by
  rintro ⟨_, _, cursor, first, _⟩
  cases cursor <;> exact first

private theorem no_incoming_hidden (x : Vertex) :
    ¬ ProjDirected edge observed x hidden :=
  fun step => step.2.1 rfl

private theorem hidden_causal : CausalNode edge treatment outcome hidden :=
  ⟨by decide, .tail (.refl treatment) trivial, .tail (.refl hidden) trivial⟩

theorem forbidden_strict : observed alternate ∧ Forbidden edge treatment outcome alternate ∧
    ¬ Forbidden (ProjDirected edge observed) treatment outcome alternate := by
  refine ⟨by change alternate ≠ hidden; decide, .inr ⟨hidden, hidden_causal, .tail (.refl hidden) trivial⟩, ?_⟩
  rintro (same | ⟨c, causal, desc⟩)
  · cases same
  · cases c with
    | treatment => exact causal.1 rfl
    | hidden =>
        have reaches := causal.2.1
        cases reaches with
        | tail _ last => exact no_incoming_hidden _ last
    | outcome =>
        have impossible : outcome = alternate := unequal_of_sink projected_sink_outcome desc
        cases impossible
    | alternate =>
        have impossible : alternate = outcome :=
          unequal_of_sink projected_sink_alternate causal.2.2
        cases impossible

theorem not_graphically_valid_projected :
    ¬ MSeparated (projectedBackdoor edge observed treatment outcome)
      (fun v => v = alternate) treatment outcome := by
  intro separated
  apply separated
  apply lost_forbidden_blocks_no_valid rank ranked
    (a := treatment) (y := outcome) (z := alternate) (adj := fun v => v = alternate)
    (by change treatment ≠ hidden; decide) (by change outcome ≠ hidden; decide)
    forbidden_strict.1 (by decide)
    forbidden_strict.2.1 rfl
  rintro v (rfl : v = alternate)
  exact forbidden_strict.2.2

private theorem directed_to_alternate : ProjDirected edge observed treatment alternate :=
  ⟨by change treatment ≠ hidden; decide, forbidden_strict.1, hidden, trivial,
    .prepend (w := alternate) (fun h => h rfl) trivial (.here alternate)⟩

theorem deletion_orders_differ :
    Backdoor (ProjDirected edge observed) treatment outcome treatment alternate ∧
      ¬ ProjDirected (Backdoor edge treatment outcome) observed treatment alternate := by
  refine ⟨⟨directed_to_alternate, ?_⟩, ?_⟩
  · rintro ⟨_, reaches⟩
    have impossible : alternate = outcome := unequal_of_sink projected_sink_alternate reaches
    cases impossible
  · rintro ⟨_, _, cursor, first, _⟩
    cases cursor with
    | treatment => exact first.1
    | hidden => exact first.2 ⟨rfl, hidden_causal.2.2⟩
    | outcome => exact first.1
    | alternate => exact first.1

#print axioms forbidden_strict
#print axioms not_graphically_valid_projected
#print axioms deletion_orders_differ

end NPAdjustment.ProjectionStrictExample
