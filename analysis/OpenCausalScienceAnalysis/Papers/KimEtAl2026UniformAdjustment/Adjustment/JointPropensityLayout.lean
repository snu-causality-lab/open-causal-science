import OpenCausalScienceAnalysis.Papers.KimEtAl2026UniformAdjustment.Adjustment.JointPropensityCircuit

/-! Number a routed active trail. The adjacent raw-bit slots at each
collider give exactly the inputs of the route's XOR report. -/

namespace NPAdjustment.JointPropensity.Circuit

open CtfLean.BowDownward CtfLean.WorldTerms
open NPAdjustment.JointPropensity.Trail

variable {V : Type} {g : Graph V} {cond : V → Prop}

structure Numbered (g : Graph V) (cond : V → Prop) (start stop : V) (n : ℕ) where
  apex : Fin (n + 1) → V
  gate : Fin n → V
  readAt : Fin n → V
  starts : Route g cond (apex 0) start
  ends : Route g cond (apex (Fin.last n)) stop
  intoLeft : ∀ r, Route g cond (apex r.castSucc) (gate r)
  intoRight : ∀ r, Route g cond (apex r.succ) (gate r)
  selected : ∀ r, cond (readAt r)
  outGate : ∀ r, Route g cond (gate r) (readAt r)

def Numbered.layout {start stop : V} {n : ℕ} (w : Numbered g cond start stop n) :
    Layout g cond (Fin (n + 1)) (Fin n) where
  source := w.apex
  gate := w.gate
  left := Fin.castSucc
  right := Fin.succ
  leftArrives := w.intoLeft
  rightArrives := w.intoRight

private def Numbered.singleton {start stop : V} (apex : V)
    (left : Route g cond apex start) (right : Route g cond apex stop) : Numbered g cond start stop 0 where
  apex := fun _ => apex
  gate := Fin.elim0
  readAt := Fin.elim0
  starts := left
  ends := right
  intoLeft := fun i => Fin.elim0 i
  intoRight := fun i => Fin.elim0 i
  selected := fun i => Fin.elim0 i
  outGate := fun i => Fin.elim0 i

private def Numbered.prepend {start middle stop : V} {n : ℕ} (later : Numbered g cond middle stop n)
    (apex observed : V) (left : Route g cond apex start) (right : Route g cond apex middle)
    (selected : cond observed) (activation : Route g cond middle observed) :
    Numbered g cond start stop (n + 1) where
  apex := Fin.cases apex later.apex
  gate := Fin.cases middle later.gate
  readAt := Fin.cases observed later.readAt
  starts := by simpa using left
  ends := by
    rw [← Fin.succ_last, Fin.cases_succ]
    exact later.ends
  intoLeft := by
    intro i
    induction i using Fin.cases with
    | zero => simpa using right
    | succ i => simpa using later.intoLeft i
  intoRight := by
    intro i
    induction i using Fin.cases with
    | zero =>
      rw [Fin.cases_succ]
      exact later.starts
    | succ i => simpa using later.intoRight i
  selected := by
    intro i
    induction i using Fin.cases with
    | zero => simpa using selected
    | succ i => simpa using later.selected i
  outGate := by
    intro i
    induction i using Fin.cases with
    | zero => simpa using activation
    | succ i => simpa using later.outGate i

theorem numbered_of_routed {start stop : V} {reports : List V}
    (routed : RoutedTrail g.parent cond start stop reports) :
    Nonempty (Numbered g cond start stop reports.length) := by
  induction routed with
  | finish apex left right => exact ⟨Numbered.singleton apex left right⟩
  | report apex observed left right selected activation rest ih =>
    exact ⟨ih.some.prepend apex observed left right selected activation⟩

private theorem xor_false_eq {x y : Bool} (h : Bool.xor x y = false) : x = y := by
  cases x <;> cases y <;> simp_all

private theorem all_raw_equal {n : ℕ} (b : Fin (n + 1) → Bool)
    (h : ∀ i : Fin n, Bool.xor (b i.castSucc) (b i.succ) = false) (i j : Fin (n + 1)) :
    b i = b j := by
  have loop (i : Fin (n + 1)) : b 0 = b i := by
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact ih.trans (xor_false_eq (h i))
  exact (loop i).symm.trans (loop j)

/-- Any record exhibiting all zero reports forces the end bits to agree.
Changing every raw bit from zero to one leaves the entire conditioned
record unchanged, while both ends change. -/
theorem Numbered.zero_reports_endpoints {start stop : V} {n : ℕ}
    (w : Numbered g cond start stop n) (startOutside : ¬ cond start) (stopOutside : ¬ cond stop)
    (noise : V → Fin (n + 1) → Bool)
    (allZero : ∀ r, (factual w.layout noise (w.readAt r)).2 r = false) :
    (factual w.layout noise start).1 0 = (factual w.layout noise stop).1 (Fin.last n) := by
  have reports (r : Fin n) : Bool.xor (rootValue w.layout noise r.castSucc)
      (rootValue w.layout noise r.succ) = false := by
    have read := (factual_correct w.layout noise (w.readAt r)).2 r (w.outGate r)
    exact read.symm.trans (allZero r)
  rw [(factual_correct w.layout noise start).1 0 w.starts startOutside,
    (factual_correct w.layout noise stop).1 (Fin.last n) w.ends stopOutside]
  exact all_raw_equal (rootValue w.layout noise) reports 0 (Fin.last n)

theorem Numbered.constant_noises_same_record {start stop : V} {n : ℕ}
    (w : Numbered g cond start stop n) (v : V) (selected : cond v) :
    factual w.layout (fun _ _ => false) v = factual w.layout (fun _ _ => true) v := by
  apply Prod.ext
  · funext r
    rw [conditioned_raw_masked _ _ _ selected, conditioned_raw_masked _ _ _ selected]
  · funext r
    by_cases route : Route g cond (w.gate r) v
    · rw [(factual_correct w.layout (fun _ _ => false) v).2 r route,
        (factual_correct w.layout (fun _ _ => true) v).2 r route]
      rfl
    · rw [unavailable_report_masked _ _ _ _ route, unavailable_report_masked _ _ _ _ route]

end NPAdjustment.JointPropensity.Circuit

#print axioms NPAdjustment.JointPropensity.Circuit.numbered_of_routed
#print axioms NPAdjustment.JointPropensity.Circuit.Numbered.zero_reports_endpoints
#print axioms NPAdjustment.JointPropensity.Circuit.Numbered.constant_noises_same_record
