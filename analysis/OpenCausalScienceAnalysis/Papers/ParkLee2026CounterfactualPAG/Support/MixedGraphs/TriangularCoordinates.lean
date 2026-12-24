import Std

namespace CtfLean.TriangularCoordinates

/-- Finite polynomial syntax over coefficients R with variables indexed by I.
    Subtraction is allowed because the coordinate ring is a ring. -/
inductive PolynomialExpr (R I : Type) where
  | constant (value : R)
  | var (index : I)
  | add (lhs rhs : PolynomialExpr R I)
  | sub (lhs rhs : PolynomialExpr R I)
  | mul (lhs rhs : PolynomialExpr R I)

namespace PolynomialExpr

def subst {R I J : Type} (f : I → PolynomialExpr R J) :
    PolynomialExpr R I → PolynomialExpr R J
  | .constant c => .constant c
  | .var i => f i
  | .add p q => .add (subst f p) (subst f q)
  | .sub p q => .sub (subst f p) (subst f q)
  | .mul p q => .mul (subst f p) (subst f q)

def eval {R I A : Type} [Add A] [Sub A] [Mul A] (coef : R → A) (x : I → A) :
    PolynomialExpr R I → A
  | .constant c => coef c
  | .var i => x i
  | .add p q => eval coef x p + eval coef x q
  | .sub p q => eval coef x p - eval coef x q
  | .mul p q => eval coef x p * eval coef x q

theorem eval_subst {R I J A : Type} [Add A] [Sub A] [Mul A]
    (coef : R → A) (x : J → A) (f : I → PolynomialExpr R J) (p : PolynomialExpr R I) :
    eval coef x (subst f p) = eval coef (fun i => eval coef x (f i)) p := by
  induction p with
  | constant => rfl
  | var => rfl
  | add _ _ hp hq => simp [subst, eval, hp, hq]
  | sub _ _ hp hq => simp [subst, eval, hp, hq]
  | mul _ _ hp hq => simp [subst, eval, hp, hq]

end PolynomialExpr

abbrev Lower {I : Type} (rank : I → Nat) (i : I) := { j : I // rank j < rank i }

variable {R I A : Type}

/-- A polynomial guard for triangularity. All correction terms for coordinate i
    use only lower-rank coordinates, with ties permitted within a block. -/
abbrev Corrections (R : Type) {I : Type} (rank : I → Nat) :=
  (i : I) → PolynomialExpr R (Lower rank i)

def forwardTerm (rank : I → Nat) (correction : Corrections R rank) (i : I) :
    PolynomialExpr R I :=
  .add (.var i) ((correction i).subst (fun j => .var j.val))

/-- Each inverse coordinate is itself an explicit finite polynomial expression. -/
def inverseTerm (rank : I → Nat) (correction : Corrections R rank) (i : I) :
    PolynomialExpr R I :=
  .sub (.var i) ((correction i).subst (fun j => inverseTerm rank correction j.val))
termination_by rank i

section Evaluation

variable [Add A] [Sub A] [Mul A]

def forward (coef : R → A) (rank : I → Nat) (correction : Corrections R rank) (x : I → A) :
    I → A := fun i => (forwardTerm rank correction i).eval coef x

def inverse (coef : R → A) (rank : I → Nat) (correction : Corrections R rank) (y : I → A) :
    I → A := fun i => (inverseTerm rank correction i).eval coef y

theorem forward_at (coef : R → A) (rank : I → Nat) (correction : Corrections R rank)
    (x : I → A) (i : I) :
    forward coef rank correction x i = x i + (correction i).eval coef (fun j => x j.val) := by
  simp [forward, forwardTerm, PolynomialExpr.eval, PolynomialExpr.eval_subst]

theorem inverse_at (coef : R → A) (rank : I → Nat) (correction : Corrections R rank)
    (y : I → A) (i : I) :
    inverse coef rank correction y i =
      y i - (correction i).eval coef (fun j => inverse coef rank correction y j.val) := by
  unfold inverse
  rw [inverseTerm]
  simp only [PolynomialExpr.eval, PolynomialExpr.eval_subst]

theorem inverse_forward_at (coef : R → A) (rank : I → Nat)
    (correction : Corrections R rank) (x : I → A) (cancel : ∀ a b : A, a + b - b = a) (i : I) :
    inverse coef rank correction (forward coef rank correction x) i = x i := by
  have hLower : (fun j : Lower rank i => inverse coef rank correction
      (forward coef rank correction x) j.val) = (fun j : Lower rank i => x j.val) := by
    funext j
    exact inverse_forward_at coef rank correction x cancel j.val
  rw [inverse_at, forward_at, hLower]
  exact cancel _ _
termination_by rank i

theorem forward_inverse_at (coef : R → A) (rank : I → Nat)
    (correction : Corrections R rank) (y : I → A) (cancel : ∀ a b : A, a - b + b = a) (i : I) :
    forward coef rank correction (inverse coef rank correction y) i = y i := by
  rw [forward_at]
  let a := (correction i).eval coef (fun j => inverse coef rank correction y j.val)
  change inverse coef rank correction y i + a = y i
  exact (congrArg (fun z => z + a) (inverse_at coef rank correction y i)).trans (cancel _ _)

theorem triangular_inverse (coef : R → A) (rank : I → Nat)
    (correction : Corrections R rank) (cancel₁ : ∀ a b : A, a + b - b = a)
    (cancel₂ : ∀ a b : A, a - b + b = a) :
    (∀ x, inverse coef rank correction (forward coef rank correction x) = x) ∧
    (∀ y, forward coef rank correction (inverse coef rank correction y) = y) :=
  ⟨fun x => funext (inverse_forward_at coef rank correction x cancel₁),
   fun y => funext (forward_inverse_at coef rank correction y cancel₂)⟩

/-- The two substitutions undo one another on every polynomial expression,
    in any interpretation with the stated cancellation identities. -/
theorem triangular_substitutions (coef : R → A) (rank : I → Nat)
    (correction : Corrections R rank) (cancel₁ : ∀ a b : A, a + b - b = a)
    (cancel₂ : ∀ a b : A, a - b + b = a) (x : I → A) (p : PolynomialExpr R I) :
    ((p.subst (inverseTerm rank correction)).subst (forwardTerm rank correction)).eval coef x =
      p.eval coef x ∧
    ((p.subst (forwardTerm rank correction)).subst (inverseTerm rank correction)).eval coef x =
      p.eval coef x := by
  simp only [PolynomialExpr.eval_subst]
  exact ⟨congrArg (fun a => p.eval coef a)
      ((triangular_inverse coef rank correction cancel₁ cancel₂).1 x),
    congrArg (fun a => p.eval coef a)
      ((triangular_inverse coef rank correction cancel₁ cancel₂).2 x)⟩

end Evaluation

#print axioms inverseTerm
#print axioms triangular_inverse
#print axioms triangular_substitutions

end CtfLean.TriangularCoordinates
