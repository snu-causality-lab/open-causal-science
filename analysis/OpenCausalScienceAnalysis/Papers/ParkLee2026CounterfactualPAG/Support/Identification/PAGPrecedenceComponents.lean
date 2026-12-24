import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGPrincipalIdealWeights

/-! The components and principal ideals of the manuscript's actual
precedence graph, and their whole-kernel weight assembly. -/

namespace CtfLean.PAGPrecedenceComponents

open BowDownward LatentProjection MSeparation LEGResponseRepresentation
open WorldTerms FiniteExogenous KernelSemantics KernelFactorization
open PAGParallelAncestry PAGOrdinaryKernelCombination PAGPrincipalIdealWeights
open scoped BigOperators

variable {V : Type} (reference : Diagram V) (D : V → Prop)

def componentSetoid : Setoid (Subtype D) where
  r := fun x y => ReachWithin (PrecedenceArc reference) D x.val y.val ∧
    ReachWithin (PrecedenceArc reference) D y.val x.val
  iseqv := ⟨fun x => ⟨.refl x.property, .refl x.property⟩,
    fun h => ⟨h.2, h.1⟩, fun a b => ⟨a.1.trans b.1, b.2.trans a.2⟩⟩

def Component := Quotient (componentSetoid reference D)

def component (x : Subtype D) : Component reference D :=
  Quotient.mk (componentSetoid reference D) x

private def precedes (p q : Component reference D) : Prop :=
  Quotient.liftOn₂ p q (fun (x y : Subtype D) => ReachWithin (PrecedenceArc reference) D x.val y.val)
    (fun _ _ _ _ (a : (componentSetoid reference D).r _ _) (b : (componentSetoid reference D).r _ _) =>
      propext ⟨fun path => a.2.trans (path.trans b.1), fun path => a.1.trans (path.trans b.2)⟩)

instance componentOrder : PartialOrder (Component reference D) where
  le := precedes reference D
  le_refl := fun q => Quotient.inductionOn q (fun x => ReachWithin.refl x.property)
  le_trans := by
    intro p q r
    refine Quotient.inductionOn₃ p q r ?_
    intro _ _ _ left right
    exact ReachWithin.trans left right
  le_antisymm := by
    intro p q
    refine Quotient.inductionOn₂ p q ?_
    intro _ _ left right
    exact Quotient.sound ⟨left, right⟩

instance [Finite V] : Finite (Component reference D) :=
  inferInstanceAs (Finite (Quotient (componentSetoid reference D)))

noncomputable instance [Finite V] : Fintype (Component reference D) :=
  Fintype.ofFinite _

noncomputable instance : DecidableEq (Component reference D) :=
  Classical.decEq _

/-- Vertices of an arbitrary set of precedence components. -/
def vertices (A : Finset (Component reference D)) (x : V) : Prop :=
  ∃ h : D x, component reference D ⟨x,h⟩ ∈ A

theorem component_order_exact (x y : Subtype D) :
    component reference D x ≤ component reference D y ↔
      ReachWithin (PrecedenceArc reference) D x.val y.val := Iff.rfl

theorem component_ideal_vertices [Finite V] (p : Component reference D) (x : V) :
    vertices reference D (principal p) x ↔ ∃ h : D x, component reference D ⟨x,h⟩ ≤ p := by
  simp only [vertices, mem_principal]

private theorem vertices_downward {A : Finset (Component reference D)} (down : Downward A) :
    Downset reference D (vertices reference D A) := by
  refine ⟨fun _ hx => hx.1, ?_⟩
  rintro x y path ⟨inY, member⟩
  exact ⟨path.1, down _ _ ((component_order_exact reference D ⟨x,path.1⟩ ⟨y,inY⟩).mpr path) member⟩

private theorem vertices_union (A B : Finset (Component reference D)) :
    vertices reference D (A ∪ B) = fun x => vertices reference D A x ∨ vertices reference D B x := by
  funext x
  apply propext
  constructor
  · rintro ⟨inside, here⟩
    exact (Finset.mem_union.mp here).elim (fun inA => .inl ⟨inside,inA⟩)
      (fun inB => .inr ⟨inside,inB⟩)
  · rintro (⟨inside, inA⟩ | ⟨inside, inB⟩)
    · exact ⟨inside, Finset.mem_union.mpr (.inl inA)⟩
    · exact ⟨inside, Finset.mem_union.mpr (.inr inB)⟩

private theorem vertices_inter (A B : Finset (Component reference D)) :
    vertices reference D (A ∩ B) = fun x => vertices reference D A x ∧ vertices reference D B x := by
  funext x
  apply propext
  constructor
  · rintro ⟨inside, here⟩
    exact ⟨⟨inside, (Finset.mem_inter.mp here).1⟩, ⟨inside, (Finset.mem_inter.mp here).2⟩⟩
  · rintro ⟨⟨inside, inA⟩, ⟨_, inB⟩⟩
    exact ⟨inside, Finset.mem_inter.mpr ⟨inA,inB⟩⟩

variable [Finite V]

private theorem vertices_all :
    vertices reference D (Finset.univ : Finset (Component reference D)) = D := by
  funext x
  exact propext ⟨fun has => has.1, fun there => ⟨there, Finset.mem_univ _⟩⟩

/-- The actual model kernel for D is recovered by the common weight
program from its recovered principal ideal kernels. -/
theorem exact_ordinary_kernel_from_principal_ideals {actual mag : Diagram V}
    (refMAG : BaseMAG reference) (finite : Enumerated V) (targetMAG : BaseMAG mag)
    (equiv : MarkovEquivalent reference mag) (diagram : CompatibleWith mag actual)
    {Value : V → Type} {State : Type} {graph : WorldTerms.Graph V}
    (model : LocalModel Value State graph) (law : FiniteLaw State ℝ)
    (compat : ∀ X Y, Nonadjacent (Spouses actual) X Y →
      Independent (mass law) (model.stateBlock X) (model.stateBlock Y))
    (positive : ∀ row, 0 < observedMass model.toModel law row)
    (recovered : Component reference D → Valuation Value → ℝ)
    (recovers : ∀ p, recovered p =
      kernelMass model.toModel law (vertices reference D (principal p))) :
    (fun row => ∏ p : Component reference D, weight (fun q => recovered q row) p) =
      kernelMass model.toModel law D := by
  classical
  funext row
  let Q := fun A => kernelMass model.toModel law (vertices reference D A) row
  have empty : Q ∅ = 1 := by
    have noVertices : vertices reference D ∅ = unionOf [] := by
      funext x
      simp [vertices, unionOf]
    change kernelMass model.toModel law (vertices reference D ∅) row = 1
    rw [noVertices, kernelMass_factorization model law (Spouses actual) compat [] .nil row]
    rfl
  have combines (A B : Finset (Component reference D)) (downA : Downward A) (downB : Downward B) :
      Q (A ∪ B) * Q (A ∩ B) = Q A * Q B := by
    unfold Q
    rw [vertices_union, vertices_inter]
    exact kernelMass_downsets_union_intersection refMAG finite targetMAG equiv diagram
      (vertices_downward reference D downA) (vertices_downward reference D downB) model law compat row
  have assembled := principal_ideal_weights_recover_downset Q empty
    (fun S _ => positive_kernel_of_positive_observation model.toModel law (vertices reference D S) row
      (positive row)) combines (fun p => recovered p row) (fun p => congrFun (recovers p) row)
    Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  exact assembled.symm.trans
    (congrArg (fun inside => kernelMass model.toModel law inside row) (vertices_all reference D))

#print axioms component_order_exact
#print axioms exact_ordinary_kernel_from_principal_ideals

end CtfLean.PAGPrecedenceComponents
