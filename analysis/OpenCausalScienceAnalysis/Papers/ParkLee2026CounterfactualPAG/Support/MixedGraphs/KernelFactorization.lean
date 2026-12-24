import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Support.MixedGraphs.FiniteExogenous
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.KernelSemantics

/-! Factorization of an ordinary kernel across nonadjacent retained blocks,
at one common full row. Each factor clamps all variables outside its own block. -/

namespace CtfLean.KernelFactorization

open WorldTerms KernelSemantics FiniteExogenous

universe u v w l

variable {Var : Type u} {Value : Var → Type v} {Exo : Type w} {graph : Graph Var}
variable {Weight : Type} [Add Weight] [Zero Weight] [One Weight] [LE Weight]

noncomputable def mass (law : FiniteLaw Exo Weight) : EventMass Exo Weight := by
  classical
  exact fun e => eventMass law e

private def blockRow (localModel : LocalModel Value Exo graph) (block : Var → Prop)
    (row : Valuation Value) (coordinates : (x : Subtype block) → localModel.Local x.val) : Prop :=
  ∀ x : Subtype block,
    localModel.mechanism x.val (coordinates x) (fun p _ => row p) = row x.val

private theorem kernelMass_eq_blockRow (localModel : LocalModel Value Exo graph)
    (law : FiniteLaw Exo Weight) (block : Var → Prop) (row : Valuation Value) :
    kernelMass localModel.toModel law block row =
      mass law (fun s => blockRow localModel block row (localModel.stateBlock block s)) := by
  classical
  unfold kernelMass mass
  apply eventMass_eq_of_equivalence
  intro state
  rw [kernel_event_iff_parent_constraints]
  constructor
  · intro h x
    exact h x.val x.property
  · intro h x hx
    exact h ⟨x, hx⟩

theorem kernelMass_split [Mul Weight] (localModel : LocalModel Value Exo graph)
    (law : FiniteLaw Exo Weight) (left right : Var → Prop) (row : Valuation Value)
    (independent : Independent (mass law) (localModel.stateBlock left) (localModel.stateBlock right)) :
    kernelMass localModel.toModel law (fun x => left x ∨ right x) row =
      kernelMass localModel.toModel law left row * kernelMass localModel.toModel law right row := by
  rw [kernelMass_eq_blockRow, kernelMass_eq_blockRow, kernelMass_eq_blockRow]
  rw [← independent (blockRow localModel left row) (blockRow localModel right row)]
  apply congrArg (mass law)
  funext state
  apply propext
  constructor
  · intro h
    exact ⟨fun x => h ⟨x.val, Or.inl x.property⟩, fun x => h ⟨x.val, Or.inr x.property⟩⟩
  · intro h x
    exact x.property.elim (fun hLeft => h.1 ⟨x.val, hLeft⟩) (fun hRight => h.2 ⟨x.val, hRight⟩)

def unionOf (blocks : List (Var → Prop)) (x : Var) : Prop :=
  ∃ block ∈ blocks, block x

private theorem unionOf_cons (block : Var → Prop) (blocks : List (Var → Prop)) :
    unionOf (block :: blocks) = fun x => block x ∨ unionOf blocks x := by
  funext x
  apply propext
  constructor
  · rintro ⟨candidate, membership, hx⟩
    rcases List.mem_cons.mp membership with same | later
    · exact Or.inl (same ▸ hx)
    · exact Or.inr ⟨candidate, later, hx⟩
  · rintro (here | ⟨candidate, later, hx⟩)
    · exact ⟨block, List.mem_cons_self, here⟩
    · exact ⟨candidate, List.mem_cons_of_mem _ later, hx⟩

private theorem nonadjacent_union (bidirected : Var → Var → Prop)
    (block : Var → Prop) (blocks : List (Var → Prop))
    (separated : ∀ other ∈ blocks, Nonadjacent bidirected block other) :
    Nonadjacent bidirected block (unionOf blocks) := by
  constructor
  · rintro x hx ⟨other, membership, hOther⟩
    exact (separated other membership).1 x hx hOther
  · rintro x y hx ⟨other, membership, hOther⟩
    exact (separated other membership).2 x y hx hOther

/-- For instance, the districts of an induced bidirected graph satisfy
the separation premise. This theorem takes a supplied list of blocks. -/
theorem kernelMass_factorization [Mul Weight] (localModel : LocalModel Value Exo graph)
    (law : FiniteLaw Exo Weight) (bidirected : Var → Var → Prop)
    (compatible : ∀ left right, Nonadjacent bidirected left right →
      Independent (mass law) (localModel.stateBlock left) (localModel.stateBlock right))
    (blocks : List (Var → Prop)) (separated : blocks.Pairwise (Nonadjacent bidirected))
    (row : Valuation Value) :
    kernelMass localModel.toModel law (unionOf blocks) row =
      (blocks.map (fun block => kernelMass localModel.toModel law block row)).prod := by
  classical
  induction blocks with
  | nil =>
    rw [kernelMass_eq_blockRow]
    change eventMass law _ = 1
    calc
      eventMass law _ = eventMass law (fun _ => True) := by
        apply eventMass_eq_of_equivalence
        intro state
        constructor
        · intro _
          trivial
        · intro _ x
          obtain ⟨block, membership, _⟩ := x.property
          exact (List.not_mem_nil membership).elim
      _ = 1 := law.normalized
  | cons block rest ih =>
    obtain ⟨headSeparated, tailSeparated⟩ := List.pairwise_cons.mp separated
    rw [unionOf_cons, kernelMass_split localModel law block (unionOf rest) row
      (compatible block (unionOf rest) (nonadjacent_union bidirected block rest headSeparated))]
    rw [ih tailSeparated]
    rfl

#print axioms kernelMass_factorization

end CtfLean.KernelFactorization
