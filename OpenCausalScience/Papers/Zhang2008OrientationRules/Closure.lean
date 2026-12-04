module
public import Std

/-! Closing a fixed skeleton under sound orientation actions. Each slot
belongs to an existing edge, with a circle represented by `none`. -/

namespace OpenCausalScience.Papers.Zhang2008OrientationRules.Closure

@[expose] public section

variable {E : Type}

abbrev Marking (E : Type) := E → Option Bool
abbrev Rule (E : Type) := Marking E → E → Bool → Bool

def Agrees (full : E → Bool) (current : Marking E) : Prop :=
  ∀ e mark, current e = some mark → full e = mark

def Sound (models : (E → Bool) → Prop) (rule : Rule E) : Prop :=
  ∀ current e mark full, models full → Agrees full current →
    rule current e mark = true → full e = mark

def withMark [DecidableEq E] (current : Marking E) (e : E) (mark : Bool) : Marking E :=
  fun v => if v = e then some mark else current v

theorem agrees_withMark_iff [DecidableEq E] {full : E → Bool} {current : Marking E}
    {e : E} {mark : Bool} (blank : current e = none) :
    Agrees full (withMark current e mark) ↔ Agrees full current ∧ full e = mark := by
  constructor
  · intro agrees
    refine ⟨?_, agrees e mark (by simp [withMark])⟩
    intro v b h
    have different : v ≠ e := by
      intro same
      subst v
      simp [blank] at h
    exact agrees v b (by simpa [withMark, different] using h)
  · rintro ⟨agrees, fixed⟩ v b h
    by_cases same : v = e
    · subst v
      have equal : mark = b := by simpa [withMark] using h
      exact fixed.trans equal
    · exact agrees v b (by simpa [withMark, same] using h)

def next (rule : Rule E) (current : Marking E) : List E → Option (E × Bool)
  | [] => none
  | e :: pending =>
    if current e = none ∧ rule current e false = true then some (e, false)
    else if current e = none ∧ rule current e true = true then some (e, true)
    else next rule current pending

theorem next_sound (rule : Rule E) (current : Marking E) (pending : List E)
    {e : E} {mark : Bool} (choice : next rule current pending = some (e, mark)) :
    e ∈ pending ∧ current e = none ∧ rule current e mark = true := by
  induction pending with
  | nil => simp [next] at choice
  | cons v rest ih =>
    by_cases tail : current v = none ∧ rule current v false = true
    · have eq : (v, false) = (e, mark) := Option.some.inj (by simpa [next, tail] using choice)
      obtain ⟨he, hm⟩ := Prod.mk.inj eq
      subst e
      subst mark
      exact ⟨List.mem_cons_self, tail⟩
    · by_cases head : current v = none ∧ rule current v true = true
      · have eq : (v, true) = (e, mark) := Option.some.inj (by simpa only [next, ite_eq_right tail, ite_eq_left head] using choice)
        obtain ⟨he, hm⟩ := Prod.mk.inj eq
        subst e
        subst mark
        exact ⟨List.mem_cons_self, head⟩
      · obtain ⟨mem, hit⟩ := ih (by simpa [next, tail, head] using choice)
        exact ⟨List.mem_cons_of_mem _ mem, hit⟩

theorem next_eq_none_iff (rule : Rule E) (current : Marking E) (pending : List E) :
    next rule current pending = none ↔
      ∀ e ∈ pending, ∀ mark, current e = none → rule current e mark ≠ true := by
  induction pending with
  | nil => simp [next]
  | cons v rest ih =>
    by_cases tail : current v = none ∧ rule current v false = true
    · simp only [next, ite_eq_left tail, Option.some_ne_none, false_iff]
      intro disabled
      exact disabled v List.mem_cons_self false tail.1 tail.2
    · by_cases head : current v = none ∧ rule current v true = true
      · simp only [next, ite_eq_right tail, ite_eq_left head, Option.some_ne_none, false_iff]
        intro disabled
        exact disabled v List.mem_cons_self true head.1 head.2
      · rw [next, ite_eq_right tail, ite_eq_right head, ih]
        constructor
        · intro disabled e mem mark blank on
          rcases List.mem_cons.mp mem with rfl | mem
          · cases mark
            · exact tail ⟨blank, on⟩
            · exact head ⟨blank, on⟩
          · exact disabled e mem mark blank on
        · intro disabled e mem
          exact disabled e (List.mem_cons_of_mem _ mem)

structure Result (E : Type) where
  marks : Marking E
  pending : List E
  steps : Nat

variable [DecidableEq E]

private theorem erase_shorter {e : E} {pending : List E} (mem : e ∈ pending) :
    (pending.erase e).length < pending.length := by
  have length := List.length_erase_of_mem mem
  have pos := List.length_pos_of_mem mem
  omega

def close (rule : Rule E) (current : Marking E) (pending : List E) : Result E :=
  match h : next rule current pending with
  | none => ⟨current, pending, 0⟩
  | some (e, mark) =>
    let result := close rule (withMark current e mark) (pending.erase e)
    ⟨result.marks, result.pending, result.steps + 1⟩
termination_by pending.length
decreasing_by exact erase_shorter (next_sound rule current pending h).1

/-- Closure finds a fixed point of the supplied rule predicates. It preserves
all compatible completions and uses at most the original number of slots. -/
theorem close_spec (rule : Rule E) (models : (E → Bool) → Prop) (sound : Sound models rule)
    (current : Marking E) (pending : List E) :
    let result := close rule current pending
    next rule result.marks result.pending = none ∧
      result.steps + result.pending.length = pending.length ∧
      ∀ full, models full → (Agrees full result.marks ↔ Agrees full current) := by
  dsimp only
  cases choice : next rule current pending with
  | none =>
    rw [close, choice]
    exact ⟨choice, Nat.zero_add _, fun _ _ => Iff.rfl⟩
  | some picked =>
    obtain ⟨e, mark⟩ := picked
    have selected := next_sound rule current pending choice
    have smaller := erase_shorter selected.1
    have rest := close_spec rule models sound (withMark current e mark) (pending.erase e)
    rw [close, choice]
    obtain ⟨done, steps, sem⟩ := rest
    refine ⟨done, ?_, ?_⟩
    · have length := List.length_erase_of_mem selected.1
      change ((close rule (withMark current e mark) (pending.erase e)).steps + 1) +
        (close rule (withMark current e mark) (pending.erase e)).pending.length = pending.length
      omega
    · intro full valid
      apply (sem full valid).trans
      exact ⟨fun agrees => ((agrees_withMark_iff selected.2.1).mp agrees).1,
        fun agrees => (agrees_withMark_iff selected.2.1).mpr
          ⟨agrees, sound current e mark full valid agrees selected.2.2⟩⟩
termination_by pending.length
decreasing_by exact smaller

theorem close_covers_circles (rule : Rule E) (current : Marking E) (pending : List E)
    (covers : ∀ e, current e = none → e ∈ pending) (v : E)
    (circle : (close rule current pending).marks v = none) :
    v ∈ (close rule current pending).pending := by
  cases choice : next rule current pending with
  | none =>
    rw [close, choice] at circle ⊢
    exact covers v circle
  | some picked =>
    obtain ⟨e, mark⟩ := picked
    have selected := next_sound rule current pending choice
    have smaller := erase_shorter selected.1
    have remains : ∀ t, withMark current e mark t = none → t ∈ pending.erase e := by
      intro t blank
      have different : t ≠ e := by
        rintro rfl
        simp [withMark] at blank
      exact (List.mem_erase_of_ne different).mpr (covers t (by simpa [withMark, different] using blank))
    rw [close, choice] at circle ⊢
    exact close_covers_circles rule (withMark current e mark) (pending.erase e) remains v circle
termination_by pending.length
decreasing_by exact smaller

/-- Starting with every circle in the endpoint list gives closure at
every circle of the returned marking. -/
theorem close_fixed_point (rule : Rule E) (models : (E → Bool) → Prop) (sound : Sound models rule)
    (current : Marking E) (pending : List E) (covers : ∀ e, current e = none → e ∈ pending)
    (v : E) (mark : Bool) (circle : (close rule current pending).marks v = none) :
    rule (close rule current pending).marks v mark = false := by
  have result := close_spec rule models sound current pending
  have member := close_covers_circles rule current pending covers v circle
  exact Bool.eq_false_iff.mpr ((next_eq_none_iff _ _ _).mp result.1 v member mark circle)

end
end OpenCausalScience.Papers.Zhang2008OrientationRules.Closure
