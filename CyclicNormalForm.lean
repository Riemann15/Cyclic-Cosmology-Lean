import Mathlib

/-!
# Algebraic core of the closed cyclic rolling-scalar normal form

Candidate Lean 4 source. Not kernel-checked in the present workspace.
These lemmas concern explicit algebraic hypotheses on real numbers only.
They do not formalize the Einstein equations, periodic ODE flow, Floquet
theorem, integration, or the sharp variational period bounds.
-/

namespace CyclicNormalForm

/-- Four-dimensional positive normal form: Z = X + g * Y. -/
theorem reduce3
    (g w X Y Xdot Ydot gdot : ℝ)
    (hw : 0 < w)
    (hX : Xdot = -g * (1 + 3 / w) * X + (1 - 3 * g^2 / w) * Y)
    (hY : Ydot = (1 + 3 / w) * X + g * (1 + 3 / w) * Y)
    (hg : gdot = w - 1 - g^2) :
    Xdot + gdot * Y + g * Ydot = w * Y ∧
    Ydot = (1 + 3 / w) * (X + g * Y) := by
  constructor
  · rw [hX, hY, hg]
    field_simp [ne_of_gt hw] <;> ring
  · rw [hY]
    ring

/-- Algebraic form of the spatial-dimension extension. -/
theorem reduceN
    (n g w X Y Xdot Ydot gdot : ℝ)
    (hw : 0 < w)
    (hX : Xdot = -g * (n / w + (n - 1) / 2) * X +
      (1 - n * g^2 / w) * Y)
    (hY : Ydot = (n - 2 + n / w) * X +
      g * (n / w + (n - 1) / 2) * Y)
    (hg : gdot = w - 1 - g^2) :
    Xdot + gdot * Y + g * Ydot =
      (n - 3) / 2 * g * (X + g * Y) + w * Y ∧
    Ydot = (n - 2 + n / w) * (X + g * Y) -
      (n - 3) / 2 * g * Y := by
  constructor
  · rw [hX, hY, hg]
    field_simp [ne_of_gt hw] <;> ring
  · rw [hY]
    field_simp [ne_of_gt hw] <;> ring

/-- A positive two-by-two determinant-one matrix has trace greater than two. -/
theorem positiveMatrixTrace
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hdet : a*d - b*c = 1) :
    2 < a+d := by
  have hbc : 0 < b*c := mul_pos hb hc
  have had : 1 < a*d := by linarith
  by_contra! h
  have hprod : 0 ≤ (2 - (a+d)) * (2 + (a+d)) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  nlinarith [sq_nonneg (a-d)]

/-- The null and dominant-energy algebraic identities used in the draft. -/
theorem densityPressure (u v acc : ℝ) :
    3*(v^2 + u^2) + (2*u*acc - 3*v^2 - u^2) = 2*u*(acc+u) ∧
    3*(v^2 + u^2) - (2*u*acc - 3*v^2 - u^2) =
      2*(3*v^2 + 2*u^2 - u*acc) := by
  constructor <;> ring

end CyclicNormalForm

#print axioms CyclicNormalForm.reduce3
#print axioms CyclicNormalForm.reduceN
#print axioms CyclicNormalForm.positiveMatrixTrace
#print axioms CyclicNormalForm.densityPressure
