import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutTerms

/-! Failure witnesses concern the probability of the full conjunction. -/
noncomputable section
namespace CtfLean.CutTerms


open Mec.CtfMec.CutSuccess
open WorldTerms Congruence NormalizedComponentAtoms CanonicalTermDAG TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open PAGParallelInvisibleBow PAGKnownDiagramWorlds RationalFailureCounterpairs FullPrimitiveWorldSemantics
open scoped Classical

open BowDownward LatentProjection PAGStandardAugmentation
variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable {q : Query I B X} {s : Plan q} {g : WorldTerms.Graph (Fin n)}
variable {reference : Diagram (Fin n)} {bi : Fin n → Fin n → Prop}

def Reduced (q : Query I B X) (s : Plan q) :=
  ∀ i p a, s i p = .inl a → Given q p → a ≠ q.want p

variable [∀ v, Nontrivial (X v)]

theorem distinguish (red : Reduced q s) {i : I} {p} {a : X p} (fixed : s i p = .inl a) :
    ∃ f, Matches q f ∧ f p ≠ a := by
  by_cases given : Given q p
  · exact ⟨q.want,fun _ _ => rfl,(red i p a fixed given).symm⟩
  obtain ⟨b,apart⟩ := exists_ne a
  refine ⟨Function.update q.want p b,?_,by simpa using apart⟩
  intro v hv
  exact Function.update_of_ne (show v ≠ p from fun h => given (h ▸ hv)) _ _

theorem separate (red : Reduced q s) {i j : I} {p}
    (ne : kind (s i p) ≠ kind (s j p)) :
    ∃ f, Matches q f ∧ input s f i p ≠ input s f j p := by
  cases h : s i p with
  | inl a =>
    cases k : s j p with
    | inl b =>
      refine ⟨q.want,fun _ _ => rfl,?_⟩
      simpa [input,h,k,kind] using ne
    | inr z =>
      obtain ⟨f,ok,d⟩ := distinguish red h
      exact ⟨f,ok,by simpa [input,h,k,kind] using d.symm⟩
  | inr z =>
    cases k : s j p with
    | inl b =>
      obtain ⟨f,ok,d⟩ := distinguish red k
      exact ⟨f,ok,by simpa [input,h,k,kind] using d⟩
    | inr w => simp [h,k,kind] at ne

variable [Fintype I] [∀ v, Fintype (X v)]

def Witness (reference : Diagram (Fin n)) (q : Query I B X) (s : Plan q) : Prop :=
  ∃ (graph : WorldTerms.Graph (Fin n)) (spouses : Fin n → Fin n → Prop),
    DiagramInClass reference graph spouses ∧
    HasRationalCounterpair observationMenu spouses (atoms q s graph)

theorem fixed_bow (red : Reduced q s) (belongs : DiagramInClass reference g bi)
    {i : I} (live : Live q s (parents g) i)
    {p} (edge : g.parent p (q.owner i)) (bow : bi p (q.owner i))
    {a : X p} (fixed : s i p = .inl a) : Witness reference q s := by
  obtain ⟨f,ok,apart⟩ := distinguish red fixed
  let A := normal q s g
  have held : HasNode A (q.owner i) := ⟨_,retained s g live⟩
  let block : Fin n → Prop :=
    fun v => HasNode A v ∧ Walk (biEdge (ambient g bi) (HasNode A)) (q.owner i) v
  have district : District (ambient g bi) (HasNode A) block := ⟨_,held,fun _ => Iff.rfl⟩
  have child : block (q.owner i) := ⟨held,.refl _⟩
  refine ⟨g,bi,belongs,rejected_structural_query_has_rational_counterpair observationMenu bi
    belongs.choose_spec.2.2.symmetric _ ?_⟩
  rintro (bad | ⟨_,unique,guards,available⟩)
  · exact consistent s g bad
  · by_cases hp : HasNode A p
    · have inside : block p := ⟨hp,.tail (.refl _) ⟨held,hp,.inr bow⟩⟩
      have inp := row_input s g ok live edge unique (guards block district) child
      have same : f p = input s f i p :=
        (fullRow_output _ block (guards block district) _ (agrees s g ok) f p hp inside).symm.trans inp
      exact apart (by simpa [input,fixed,kind] using same)
    · exact bow_child_district_unavailable edge bow child (fun h => hp h.1) (available block district)

theorem clash (red : Reduced q s) (belongs : DiagramInClass reference g bi)
    {i j : I} (li : Live q s (parents g) i) (lj : Live q s (parents g) j)
    {p} (left : g.parent p (q.owner i)) (right : g.parent p (q.owner j))
    (linked : q.owner i = q.owner j ∨ bi (q.owner i) (q.owner j))
    (ne : kind (s i p) ≠ kind (s j p)) : Witness reference q s := by
  obtain ⟨f,ok,apart⟩ := separate red ne
  let A := normal q s g
  have hi : HasNode A (q.owner i) := ⟨_,retained s g li⟩
  have hj : HasNode A (q.owner j) := ⟨_,retained s g lj⟩
  let block : Fin n → Prop :=
    fun v => HasNode A v ∧ Walk (biEdge (ambient g bi) (HasNode A)) (q.owner i) v
  have district : District (ambient g bi) (HasNode A) block := ⟨_,hi,fun _ => Iff.rfl⟩
  have a : block (q.owner i) := ⟨hi,.refl _⟩
  have b : block (q.owner j) := linked.elim (fun eq => eq ▸ a)
    (fun bow => ⟨hj,.tail (.refl _) ⟨hi,hj,.inl bow⟩⟩)
  refine ⟨g,bi,belongs,rejected_structural_query_has_rational_counterpair observationMenu bi
    belongs.choose_spec.2.2.symmetric _ ?_⟩
  rintro (bad | ⟨_,unique,guards,_⟩)
  · exact consistent s g bad
  · exact apart ((row_input s g ok li left unique (guards block district) a).symm.trans
      (row_input s g ok lj right unique (guards block district) b))

#print axioms separate
#print axioms fixed_bow
#print axioms clash
end CtfLean.CutTerms
