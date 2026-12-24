import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutGeometry
import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutSequence

/-!
# CUT-REDUCE line 1

Process a fixed list of queried responses. After a first visit, process
all external suppliers of the selected response before resuming that
list. A repeated bucket produces no new work.
-/

noncomputable section
namespace Mec.CtfMec.CutVisit
open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection Mec.CtfMec.CutSequence
open scoped Classical

variable {n : ℕ} {I B D : Type} {X : Fin n → Type} {q : Query I B X}
  {s : Plan q} {ext : Fin n → Fin n → Prop} {H : D → Parents n} {vis : Visible n}
  {done todo out : List I} {children : I → List I} {i : I}

def SuppliesOutside (q : Query I B X) (s : Plan q) (ext : Fin n → Fin n → Prop)
    (i j : I) : Prop :=
  block q i ≠ block q j ∧ ext (q.owner i) (q.owner j) ∧ Supplies q s i j

def Children (q : Query I B X) (s : Plan q) (ext : Fin n → Fin n → Prop)
    (children : I → List I) : Prop :=
  ∀ i j, i ∈ children j ↔ SuppliesOutside q s ext i j

def seen (q : Query I B X) (done : List I) (i : I) : Prop :=
  ∃ j ∈ done, block q j = block q i

/-- Remaining tasks, responses selected so far, and final selections.
The newest selection is stored first. -/
inductive Visit (q : Query I B X) (children : I → List I) :
    List I → List I → List I → Prop
  | stop {done : List I} : Visit q children [] done done
  | skip {i : I} {todo done out : List I} : seen q done i →
      Visit q children todo done out → Visit q children (i :: todo) done out
  | take {i : I} {todo done out : List I} : ¬ seen q done i →
      Visit q children (children i ++ todo) (i :: done) out →
      Visit q children (i :: todo) done out

def remaining (q : Query I B X) (done : List I) : Finset (Fin n) :=
  Finset.univ.filter fun v => ¬ ∃ j ∈ done, block q j = q.bucket v

theorem remaining_mem {v : Fin n} :
    v ∈ remaining q done ↔ ¬ ∃ j ∈ done, block q j = q.bucket v := by
  simp [remaining]

theorem smaller (fresh : ¬ seen q done i) :
    (remaining q (i :: done)).card < (remaining q done).card := by
  apply Finset.card_lt_card
  constructor
  · intro v hv
    apply remaining_mem.mpr
    rintro ⟨j, hj, eq⟩
    exact remaining_mem.mp hv ⟨j, List.mem_cons_of_mem _ hj, eq⟩
  · intro sub
    have old : q.owner i ∈ remaining q done := remaining_mem.mpr fresh
    exact remaining_mem.mp (sub old) ⟨i, by simp, rfl⟩

/-- New visits decrease the number of unseen underlying variables.
Repeated visits shorten the task list. -/
theorem visit_exists (q : Query I B X) (children : I → List I) (todo done : List I) :
    ∃ out, Visit q children todo done out := by
  suffices go : ∀ k, ∀ ds, (remaining q ds).card = k →
      ∀ ts, ∃ out, Visit q children ts ds out from go _ done rfl todo
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro ds size ts
    induction ts with
    | nil => exact ⟨_, .stop⟩
    | cons a rest next =>
      by_cases known : seen q ds a
      · obtain ⟨out, h⟩ := next
        exact ⟨out, .skip known h⟩
      · have lt := smaller known
        rw [size] at lt
        obtain ⟨out, h⟩ := ih _ lt _ rfl (children a ++ rest)
        exact ⟨out, .take known h⟩

structure State (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (children : I → List I) (todo done : List I) : Prop where
  unique : ∀ i ∈ done, ∀ j ∈ done, block q i = block q j → i = j
  root : ∀ i, q.queried i → seen q done i ∨ i ∈ todo
  closure : ∀ j ∈ done, ∀ i ∈ children j, seen q done i ∨ i ∈ todo
  selected : ∀ i ∈ done, ∀ d, Live q s (H d) i
  pending : ∀ i ∈ todo, ∀ d, Live q s (H d) i

theorem Visit.keep (run : Visit q children todo done out) (kid : Children q s ext children)
    (outside : ∀ d u v, q.bucket u ≠ q.bucket v → (u ∈ H d v ↔ ext u v))
    (st : State q s H children todo done) : State q s H children [] out := by
  induction run with
  | stop => exact st
  | @skip i ts ds _ known _ ih =>
    have drop : ∀ j, seen q ds j ∨ j ∈ i :: ts → seen q ds j ∨ j ∈ ts := by
      intro j h
      rcases h with prev | mem
      · exact .inl prev
      rcases List.mem_cons.mp mem with eq | rest
      · exact .inl (eq.symm ▸ known)
      · exact .inr rest
    apply ih
    exact ⟨st.unique, fun j hj => drop j (st.root j hj),
      fun j hj k hk => drop k (st.closure j hj k hk), st.selected,
      fun j hj => st.pending j (List.mem_cons_of_mem _ hj)⟩
  | @take i ts ds _ fresh _ ih =>
    have shift : ∀ j, seen q ds j ∨ j ∈ i :: ts →
        seen q (i :: ds) j ∨ j ∈ children i ++ ts := by
      rintro j (⟨k, hk, eq⟩ | mem)
      · exact .inl ⟨k, List.mem_cons_of_mem _ hk, eq⟩
      rcases List.mem_cons.mp mem with eq | rest
      · subst j
        exact .inl ⟨i, by simp, rfl⟩
      · exact .inr (List.mem_append.mpr (.inr rest))
    have hi := st.pending i (by simp)
    apply ih
    refine ⟨?_, fun j hj => shift _ (st.root j hj), ?_, ?_, ?_⟩
    · intro a ha b hb same
      rcases List.mem_cons.mp ha with eq | h1
      · subst a
        rcases List.mem_cons.mp hb with eq | h2
        · exact eq.symm
        · exact (fresh ⟨_, h2, same.symm⟩).elim
      · rcases List.mem_cons.mp hb with eq | h2
        · subst b
          exact (fresh ⟨_, h1, same⟩).elim
        · exact st.unique _ h1 _ h2 same
    · intro j hj k hk
      rcases List.mem_cons.mp hj with eq | mem
      · subst j
        exact .inr (List.mem_append.mpr (.inl hk))
      · exact shift _ (st.closure j mem k hk)
    · intro j hj
      rcases List.mem_cons.mp hj with eq | mem
      · exact eq.symm ▸ hi
      · exact st.selected j mem
    · intro j hj d
      rcases List.mem_append.mp hj with mem | mem
      · obtain ⟨diff, edge, link⟩ := (kid j i).mp mem
        exact link.live (hi d) ((outside d _ _ diff).mpr edge)
      · exact st.pending j (List.mem_cons_of_mem _ mem) d

def pick (q : Query I B X) (out : List I) (b : B) : Option I :=
  if h : ∃ j ∈ out, block q j = b then some h.choose else none

def result (q : Query I B X) (out : List I) : Query I B X :=
  { q with pick := pick q out }

theorem pick_mem {b : B} (h : pick q out b = some i) : i ∈ out ∧ block q i = b := by
  unfold pick at h
  split at h
  · rename_i found
    rw [← Option.some.inj h]
    exact found.choose_spec
  · contradiction

theorem seen_chosen (h : seen q out i) : Chosen (result q out) (q.owner i) := by
  change ∃ j, pick q out (block q i) = some j
  unfold pick
  exact ⟨_, dite_eq_left h⟩

theorem live_result {K : Parents n} (h : Live q s K i) (out : List I) :
    Live (result q out) s K i := by
  induction h with
  | root hi => exact .root hi
  | supply a _ edge slot ih => exact Live.supply (q := result q out) a ih edge slot

theorem kind_result {v : Fin n} (out : List I) (a : Slot q v) :
    kind (q := result q out) a = kind (q := q) a := by
  cases a <;> rfl

theorem Visit.setup (run : Visit q children todo [] out) (roots : ∀ i, i ∈ todo ↔ q.queried i)
    (kid : Children q s ext children)
    (outside : ∀ d u v, q.bucket u ≠ q.bucket v → (u ∈ H d v ↔ ext u v))
    (common : ∀ d e w r p, q.bucket w = q.bucket r → p ∈ H d w →
      q.bucket p ≠ q.bucket w → p ∈ H e r)
    (hidden : ∀ d w p, p ∈ H d w → q.bucket p = q.bucket w → ¬ vis p w) :
    Setup (result q out) s H vis := by
  have init : State q s H children todo [] :=
    ⟨by simp, fun i hi => .inr ((roots i).mpr hi), by simp, by simp,
      fun i hi _ => .root ((roots i).mp hi)⟩
  have final := run.keep kid outside init
  refine ⟨?_, fun b r h => (pick_mem (q := q) (out := out) (b := b) (i := r) h).2,
    fun d b r h => live_result (final.selected r (pick_mem (q := q) (out := out) (b := b) (i := r) h).1 d) out,
    ?_, common, hidden⟩
  · intro i hi
    exact seen_chosen ((final.root i hi).resolve_right (by simp))
  · intro d b j picked v edge diff hnone
    obtain ⟨mem, bj⟩ := pick_mem (q := q) (out := out) (b := b) (i := j) picked
    have notSame : q.bucket v ≠ block q j := fun e => diff (e.trans bj)
    have arrow := (outside d v _ notSame).mp edge
    rw [kind_result (q := q) out (s j v)] at hnone
    cases slot : s j v with
    | inl a =>
      simp [slot, kind] at hnone
    | inr a =>
      have av : q.owner a.val = v := a.property
      have link := ref_supplies a slot
      have child : a.val ∈ children j := by
        apply (kid _ _).mpr
        refine ⟨?_, ?_, link⟩
        · unfold block
          rw [av]
          exact notSame
        · rw [av]
          exact arrow
      have chosen := seen_chosen ((final.closure j mem _ child).resolve_right (by simp))
      rw [av] at chosen
      exact chosen

end Mec.CtfMec.CutVisit

#print axioms Mec.CtfMec.CutVisit.remaining_mem
#print axioms Mec.CtfMec.CutVisit.smaller
#print axioms Mec.CtfMec.CutVisit.visit_exists
#print axioms Mec.CtfMec.CutVisit.Visit.keep
#print axioms Mec.CtfMec.CutVisit.pick_mem
#print axioms Mec.CtfMec.CutVisit.seen_chosen
#print axioms Mec.CtfMec.CutVisit.live_result
#print axioms Mec.CtfMec.CutVisit.kind_result
#print axioms Mec.CtfMec.CutVisit.Visit.setup

namespace CtfLean.CutGeometry.Frame
open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection Mec.CtfMec.CutVisit CtfLean.CutTerms
open BowDownward LatentProjection PAGStandardAugmentation PAGRootedCompletion
open PAGVisibleColliderTransfer PAGParallelAncestry IntrinsicSinks
open scoped Classical

variable {n : ℕ} {I B : Type} {X : Fin n → Type} {q : Query I B X}
  {s : Plan q} {R : Diagram (Fin n)} {todo out : List I} {children : I → List I}

theorem firstVisit (F : Frame R q.bucket) (run : Visit q children todo [] out)
    (roots : ∀ i, i ∈ todo ↔ q.queried i) (kid : Children q s (possibleParent R) children) :
    Setup (result q out) s F.H (InvariantVisibility R) := by
  apply run.setup roots kid
  · intro d u v diff
    exact ⟨fun h => ((parent_mem _).mp h).1,
      fun e => (parent_mem _).mpr ⟨e, .inl diff⟩⟩
  · intro d e w r p same edge outside
    exact (parent_mem _).mpr ⟨F.uniform outside same ((parent_mem _).mp edge).1,
      .inl (fun h => outside (h.trans same.symm))⟩
  · intro d w p edge same
    exact internal_possible_parent_is_invisible F.marks p w same ((parent_mem _).mp edge).1

theorem visitSetup (F : Frame R q.bucket) (run : Visit q children todo [] out)
    (roots : ∀ i, i ∈ todo ↔ q.queried i) (kid : Children q s (possibleParent R) children)
    (chosen : q.pick = pick q out) : Setup q s F.H (InvariantVisibility R) := by
  have cfg := F.firstVisit run roots kid
  unfold result at cfg
  rw [← chosen] at cfg
  exact cfg

theorem firstVisit_exists [Fintype I] (F : Frame R q.bucket) (s : Plan q) :
    ∃ todo children out, (∀ i, i ∈ todo ↔ q.queried i) ∧
      Children q s (possibleParent R) children ∧ Visit q children todo [] out ∧
      Setup (result q out) s F.H (InvariantVisibility R) := by
  let todo := (Finset.univ.filter q.queried).toList
  let children := fun j => (Finset.univ.filter fun i =>
    SuppliesOutside q s (possibleParent R) i j).toList
  have roots : ∀ i, i ∈ todo ↔ q.queried i := by simp [todo]
  have kid : Children q s (possibleParent R) children := by
    intro i j
    simp [children]
  obtain ⟨out, run⟩ := visit_exists q children todo []
  exact ⟨todo, children, out, roots, kid, run, F.firstVisit run roots kid⟩

#print axioms firstVisit
#print axioms visitSetup
#print axioms firstVisit_exists

end CtfLean.CutGeometry.Frame
