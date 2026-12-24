import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Results.CutDetection

/-!
# CUT-REDUCE, the one-bucket reduction at line 5

The trace lists every supplier edge, prior to the path compression in
Appendix F. It stops at the first queried response or at a crossing to
a bucket already processed. A local parent assignment is used throughout
the trace, including the optional incoming edge at the tested response.
-/

namespace Mec.CtfMec.CutSequence

open Mec.CtfMec.CutSuccess Mec.CtfMec.CutDetection

variable {n : ℕ} {I B D : Type} {X : Fin n → Type}

def block (q : Query I B X) (i : I) : B := q.bucket (q.owner i)

/-- Ranks count buckets from the end. Entering a later bucket decreases
the rank. The orientation of one bucket may be chosen independently of
every strictly later bucket. -/
structure Layout (q : Query I B X) (H : D → Parents n) (rank : B → ℕ) : Prop where
  later : ∀ d w p, p ∈ H d w → q.bucket p ≠ q.bucket w →
    rank (q.bucket w) < rank (q.bucket p)
  stable : ∀ d e w p, p ∈ H d w → q.bucket p ≠ q.bucket w → p ∈ H e w
  overlay : ∀ b d e, ∃ g,
    (∀ w, q.bucket w = b → H g w = H d w) ∧
    (∀ w, rank (q.bucket w) < rank b → H g w = H e w)

/-- An occurrence of the source response as a parent input. -/
def Supplies (q : Query I B X) (s : Plan q) (i j : I) : Prop :=
  ∃ r : Ref q (q.owner i), r.val = i ∧ s j (q.owner i) = .inr r

/-- First two alternatives of line 5. The input table is consulted only
at a response reached across a directed edge to another bucket. -/
def ExitAt (q : Query I B X) (s : Plan q) (H : D → Parents n) (seen : I → Prop)
    (i : I) : Prop :=
  q.queried i ∨ ∃ j, Supplies q s i j ∧ block q i ≠ block q j ∧
    (∃ d, q.owner i ∈ H d (q.owner j)) ∧ seen j

/-- Orientation in one bucket, represented by its parent sets there. -/
def Available (q : Query I B X) (H : D → Parents n) (i : I) (K : Parents n) : Prop :=
  ∃ d, ∀ w, q.bucket w = block q i → K w = H d w

inductive Trace (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (seen : I → Prop) (K : Parents n) : I → Prop
  | stop {i} : ExitAt q s H seen i → Trace q s H seen K i
  | hop {i j} : ¬ ExitAt q s H seen i → Supplies q s i j → block q i = block q j →
      q.owner i ∈ K (q.owner j) → Trace q s H seen K j → Trace q s H seen K i

def LocalTest (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (seen : I → Prop) (i : I) (P : Finset (Fin n)) : Prop :=
  ∃ K, Available q H i K ∧ P ⊆ K (q.owner i) ∧ Trace q s H seen K i

def LaterCorrect (q : Query I B X) (s : Plan q) (H : D → Parents n)
    (rank : B → ℕ) (seen : I → Prop) (i : I) : Prop :=
  ∀ j, rank (block q j) < rank (block q i) → (seen j ↔ marked q s H j)

variable {q : Query I B X} {s : Plan q} {H : D → Parents n} {rank : B → ℕ}
  {seen : I → Prop} {i j : I} {K : Parents n}

theorem Supplies.live (link : Supplies q s i j) (hj : Live q s K j)
    (edge : q.owner i ∈ K (q.owner j)) : Live q s K i := by
  obtain ⟨r, e, slot⟩ := link
  exact e ▸ Live.supply r hj edge slot

theorem ref_supplies {p : Fin n} (r : Ref q p) (slot : s j p = .inr r) :
    Supplies q s r.val j := by
  rcases r with ⟨i, e⟩
  change q.owner i = p at e
  subst p
  exact ⟨⟨i, rfl⟩, rfl, slot⟩

/-- A live derivation in a later bucket survives changes to earlier buckets.
This is proved from the supplier edges rather than assumed of the table. -/
theorem Layout.transfer (ok : Layout q H rank) {d e : D} (b : B)
    (same : ∀ w, rank (q.bucket w) < rank b → H e w = H d w)
    (live : Live q s (H d) i) (later : rank (block q i) < rank b) :
    Live q s (H e) i := by
  induction live with
  | root h => exact .root h
  | @supply j p r hj hp slot ih =>
    change rank (q.bucket (q.owner r.val)) < rank b at later
    rw [r.property] at later
    have next : rank (q.bucket (q.owner j)) < rank b := by
      by_cases heq : q.bucket p = q.bucket (q.owner j)
      · rw [← heq]
        exact later
      · exact lt_trans (ok.later d _ _ hp heq) later
    refine .supply r (ih next) ?_ slot
    rw [same _ next]
    exact hp

theorem Layout.trace_of_live (ok : Layout q H rank) {d : D}
    (live : Live q s (H d) i) (known : LaterCorrect q s H rank seen i) :
    Trace q s H seen (H d) i := by
  induction live with
  | root h => exact .stop (.inl h)
  | @supply j p r hj hp slot ih =>
    by_cases exit : ExitAt q s H seen r.val
    · exact .stop exit
    have link := ref_supplies r slot
    have edge : q.owner r.val ∈ H d (q.owner j) := by
      rw [r.property]
      exact hp
    by_cases same : block q r.val = block q j
    · refine .hop exit link same edge (ih ?_)
      intro k hk
      apply known k
      rw [same]
      exact hk
    · have lower := ok.later d _ _ edge same
      exact .stop (.inr ⟨j, link, same, ⟨d, edge⟩, (known j lower).mpr ⟨d, hj⟩⟩)

/-- Extend a local trace while keeping the witness for its later endpoint.
The same completion realizes every incoming edge of K in the tested bucket. -/
theorem Layout.realize (ok : Layout q H rank) (path : Trace q s H seen K i)
    (avail : Available q H i K) (known : LaterCorrect q s H rank seen i) :
    ∃ d, Live q s (H d) i ∧ ∀ w, q.bucket w = block q i → K w = H d w := by
  induction path with
  | @stop i exit =>
    obtain ⟨d, hd⟩ := avail
    rcases exit with hi | ⟨j, link, diff, ⟨c, edge⟩, seenj⟩
    · exact ⟨d, .root hi, hd⟩
    · have lower := ok.later c _ _ edge diff
      obtain ⟨e, hj⟩ := (known j lower).mp seenj
      obtain ⟨g, onBlock, above⟩ := ok.overlay (block q i) d e
      have hgj : Live q s (H g) j := ok.transfer (block q i) above hj lower
      exact ⟨g, link.live hgj (ok.stable c g _ _ edge diff),
        fun w hw => (hd w hw).trans (onBlock w hw).symm⟩
  | @hop i j _ link same edge _ ih =>
    have av : Available q H j K := by
      unfold Available at avail ⊢
      rw [← same]
      exact avail
    have kn : LaterCorrect q s H rank seen j := by
      unfold LaterCorrect at known ⊢
      rw [← same]
      exact known
    obtain ⟨d, hj, hd⟩ := ih av kn
    have ep : q.owner i ∈ H d (q.owner j) := by
      rw [← hd _ rfl]
      exact edge
    exact ⟨d, link.live hj ep, fun w hw => hd w (hw.trans same)⟩

theorem Layout.local_iff (ok : Layout q H rank) (known : LaterCorrect q s H rank seen i)
    (P : Finset (Fin n)) :
    LocalTest q s H seen i P ↔ ∃ d, Live q s (H d) i ∧ P ⊆ H d (q.owner i) := by
  constructor
  · rintro ⟨K, av, hp, path⟩
    obtain ⟨d, hi, hd⟩ := ok.realize path av known
    rw [hd _ rfl] at hp
    exact ⟨d, hi, hp⟩
  · rintro ⟨d, hi, hp⟩
    exact ⟨H d, ⟨d, fun _ _ => rfl⟩, hp, ok.trace_of_live hi known⟩

theorem Layout.marked_iff (ok : Layout q H rank) (known : LaterCorrect q s H rank seen i) :
    LocalTest q s H seen i ∅ ↔ marked q s H i := by
  rw [ok.local_iff known]
  exact ⟨fun ⟨d, h, _⟩ => ⟨d, h⟩, fun ⟨d, h⟩ => ⟨d, h, Finset.empty_subset _⟩⟩

theorem Layout.oriented_iff (ok : Layout q H rank) (known : LaterCorrect q s H rank seen i)
    (p : Fin n) : LocalTest q s H seen i {p} ↔ oriented q s H i p := by
  rw [ok.local_iff known]
  simp only [oriented, Finset.singleton_subset_iff]

/-- Parallel rounds of the reverse bucket recurrence. The previous round
is read only when the bucket strictly decreases in rank. -/
def stage (q : Query I B X) (s : Plan q) (H : D → Parents n) : ℕ → I → Prop
  | 0 => fun _ => False
  | k + 1 => fun i => LocalTest q s H (stage q s H k) i ∅

theorem Layout.stage_iff (ok : Layout q H rank) (k : ℕ) :
    ∀ i, rank (block q i) < k → (stage q s H k i ↔ marked q s H i) := by
  induction k with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ k ih =>
    intro i hi
    rw [stage]
    exact ok.marked_iff (fun j hj => ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))

theorem Layout.test_iff (ok : Layout q H rank) (s : Plan q) (i : I) (P : Finset (Fin n)) :
    LocalTest q s H (stage q s H (rank (block q i))) i P ↔
      ∃ d, Live q s (H d) i ∧ P ⊆ H d (q.owner i) :=
  ok.local_iff (fun j hj => ok.stage_iff (rank (block q i)) j hj) P

theorem Layout.test_marked (ok : Layout q H rank) (s : Plan q) (i : I) :
    LocalTest q s H (stage q s H (rank (block q i))) i ∅ ↔ marked q s H i :=
  ok.marked_iff (fun j hj => ok.stage_iff (rank (block q i)) j hj)

theorem Layout.test_oriented (ok : Layout q H rank) (s : Plan q) (i : I) (p : Fin n) :
    LocalTest q s H (stage q s H (rank (block q i))) i {p} ↔ oriented q s H i p :=
  ok.oriented_iff (fun j hj => ok.stage_iff (rank (block q i)) j hj) p

end Mec.CtfMec.CutSequence
#print axioms Mec.CtfMec.CutSequence.Supplies.live
#print axioms Mec.CtfMec.CutSequence.ref_supplies
#print axioms Mec.CtfMec.CutSequence.Layout.transfer
#print axioms Mec.CtfMec.CutSequence.Layout.trace_of_live
#print axioms Mec.CtfMec.CutSequence.Layout.realize
#print axioms Mec.CtfMec.CutSequence.Layout.local_iff
#print axioms Mec.CtfMec.CutSequence.Layout.marked_iff
#print axioms Mec.CtfMec.CutSequence.Layout.oriented_iff
#print axioms Mec.CtfMec.CutSequence.Layout.stage_iff
#print axioms Mec.CtfMec.CutSequence.Layout.test_iff
#print axioms Mec.CtfMec.CutSequence.Layout.test_marked
#print axioms Mec.CtfMec.CutSequence.Layout.test_oriented
