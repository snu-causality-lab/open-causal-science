import OpenCausalScienceAnalysis.Papers.ParkLee2026CounterfactualPAG.Graphical.Merge

/-! Reinterpret the specified values of PAST and preserve all references. -/
namespace CtfLean.CutPast

open Mec.CtfMec.Merge

variable {n m : ℕ} {X Y : Fin n → Type}

def mapSym (h : ∀ t, X t → Y t) : Sym X m → Sym Y m
  | .spec p => .spec ⟨p.1, h p.1 p.2⟩
  | .idx i => .idx i

def mapPast (h : ∀ t, X t → Y t) (R : Past X m) : Past Y m where
  var := R.var
  value i := (R.value i).map (h (R.var i))
  par i t := mapSym h (R.par i t)

theorem owner_mapSym (h : ∀ t, X t → Y t) (R : Past X m) (s : Sym X m) :
    (mapPast h R).owner (mapSym h s) = R.owner s := by
  cases s <;> rfl

theorem wellFormed_map (h : ∀ t, X t → Y t) (R : Past X m) :
    (mapPast h R).WellFormed ↔ R.WellFormed := by
  unfold Past.WellFormed
  exact forall_congr' fun i => forall_congr' fun t =>
    iff_of_eq (congrArg (· = t) (owner_mapSym h R (R.par i t)))

#print axioms owner_mapSym
#print axioms wellFormed_map

end CtfLean.CutPast
