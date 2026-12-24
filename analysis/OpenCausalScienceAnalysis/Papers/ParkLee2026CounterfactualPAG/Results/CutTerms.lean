import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutSuccess
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedDuplicateBow
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.Identification.PAGUnnestedNormalizedOccurrence
import Batteries.Tactic.OpenPrivate

/-! Every live response contributes a mechanism row, even if its value
is replaced by a queried constant during normalization. -/
noncomputable section
namespace CtfLean.CutTerms

open Mec.CtfMec.CutSuccess
open WorldTerms Congruence NormalizedComponentAtoms CanonicalTermDAG TermDAGEvaluation
open IntrinsicSinks IntrinsicKernelPath IntrinsicSource ExecutableUnconditionalDecision
open PAGParallelInvisibleBow PAGKnownDiagramWorlds RationalFailureCounterpairs FullPrimitiveWorldSemantics
open scoped Classical
open private queried chosenArgs chosen_appears makeArgument from OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Support.MixedGraphs.CanonicalTermDAG

variable {n : ℕ} {I B : Type} {X : Fin n → Type}
variable (q : Query I B X) (s : Plan q) (g : WorldTerms.Graph (Fin n))

def parents (g : WorldTerms.Graph (Fin n)) : Parents n :=
  fun x => Finset.univ.filter (fun p => g.parent p x)

@[simp] theorem parent_mem {p x : Fin n} : p ∈ parents g x ↔ g.parent p x := by
  simp [parents]

def build (v : Fin n) (i : Ref q v) : Term X g v :=
  .mechanism v fun p _edge =>
    match s i.val p with
    | .inl a => .constant p a
    | .inr j => build p j
termination_by g.rank v
decreasing_by exact g.parentBefore _edge

def args (i : I) (p : Fin n) (_ : g.parent p (q.owner i)) : Term X g p :=
  match s i p with
  | .inl a => .constant p a
  | .inr j => build q s g p j

def expr (i : I) := Term.mechanism (Value := X) (graph := g) (q.owner i) (args q s g i)

variable [Fintype I]

def atoms : List (TermAtom X g) :=
  (Finset.univ.filter q.queried).toList.map fun i => ⟨q.owner i, expr q s g i, q.want _⟩

def normal := blockAtoms (atoms q s g) (fun _ => True)

theorem occurs {i : I} (live : Live q s (parents g) i) : Appears (atoms q s g) (expr q s g i) := by
  induction live with
  | @root i hi =>
    refine ⟨⟨q.owner i,expr q s g i,q.want _⟩,List.mem_map.mpr ⟨i,?_,rfl⟩,.inl (.root _)⟩
    simpa using hi
  | @supply i v j _ par h ih =>
    obtain ⟨j,rfl⟩ := j
    have seen := QuotientModel.appears_argument ih _ ((parent_mem g).mp par)
    unfold args at seen
    rw [h] at seen
    change Appears _ (build q s g (q.owner j) ⟨j,rfl⟩) at seen
    rw [build] at seen
    exact seen

variable {q}
def Matches (q : Query I B X) (f : Valuation X) : Prop := ∀ v, Given q v → f v = q.want v

def flat (g : WorldTerms.Graph (Fin n)) (f : Valuation X) : Model X Unit g :=
  ⟨fun v _ _ => f v⟩

variable {f : Valuation X}

theorem holds (ok : Matches q f) : termEventHolds (flat g f) () (atoms q s g) := by
  intro record h
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  exact ok _ ⟨i,by simpa using hi,rfl⟩

theorem consistent : ¬ Inconsistent (atoms q s g) :=
  fun bad => not_holds_of_inconsistent (flat g q.want) () bad (holds s g (fun _ _ => rfl))

theorem agrees (ok : Matches q f) :
    AgreesWithQuery (canonical (normal q s g)) (fun x _ => f x) := by
  intro x hx value requested
  change queried (normal q s g) x hx = some value at requested
  unfold queried at requested
  split at requested
  · rename_i present
    have mem := (Option.some.inj requested) ▸ Classical.choose_spec present
    have good : ∀ a ∈ normal q s g, f a.var = a.value := by
      intro a ha
      obtain ⟨v,inputs,b,_,forced,rfl⟩ :=
        (mem_blockAtoms _ (consistent s g) (fun _ => True) a).mp ha
      exact derives_eval_eq _ _ (holds s g ok)
        ((chooseForcedValue_correct (consistent s g) _ _).mp forced)
    exact good _ mem
  · contradiction

theorem value_replaced (ok : Matches q f) {v} (t : Term X g v) :
    (replaceForced (chooseForcedValue (atoms q s g)) t).eval (flat g f) () =
    t.eval (flat g f) () := by
  cases t with
  | constant => rfl
  | mechanism x inputs =>
    rw [replaceForced]
    split
    · rename_i a forced
      exact (derives_eval_eq _ _ (holds s g ok)
        ((chooseForcedValue_correct (consistent s g) _ _).mp forced)).symm
    · rfl

def normArgs (i : I) (p : Fin n) (e : g.parent p (q.owner i)) :=
  replaceForced (chooseForcedValue (atoms q s g)) (args q s g i p e)

theorem retained {i : I} (live : Live q s (parents g) i) :
    Appears (normal q s g) (.mechanism (q.owner i) (normArgs s g i)) :=
  PAGUnnestedNormalizedOccurrence.normalized_mechanism_occurrence
    (consistent s g) (occurs q s g live)

private theorem arg_val (a : List (TermAtom X g)) {v} (t : Term X g v) (h : Appears a t) :
    (makeArgument a t h).value (fun x _ => f x) = t.eval (flat g f) () := by
  cases t <;> rfl

def input {q : Query I B X} (s : Plan q) (f : Valuation X) (i : I) (p : Fin n) :=
  (kind (s i p)).getD (f p)

theorem row_input (ok : Matches q f) {i : I} (live : Live q s (parents g) i)
    {p : Fin n} (edge : g.parent p (q.owner i)) (unique : OneNodePerVariable (normal q s g))
    {block : Fin n → Prop} (guarded : SymbolicallyConsistent (canonical (normal q s g)) block)
    (member : block (q.owner i)) :
    fullRow (canonical (normal q s g)) block (fun x _ => f x) f p = input s f i p := by
  have node : HasNode (normal q s g) (q.owner i) := ⟨_,retained s g live⟩
  rw [fullRow_parent _ block guarded _ (agrees s g ok) f _ node member p edge]
  let a := normal q s g
  have occursHere := chosen_appears a (q.owner i) node
  have same := unique _ _ _ occursHere (retained s g live)
  change (makeArgument a _ (QuotientModel.appears_argument occursHere p edge)).value _ = _
  rw [arg_val, same]
  unfold normArgs
  rw [value_replaced s g ok]
  unfold args input
  cases h : s i p with
  | inl a => rfl
  | inr j => change (build q s g p j).eval (flat g f) () = f p; rw [build]; rfl

#print axioms occurs
#print axioms retained
#print axioms row_input

end CtfLean.CutTerms
