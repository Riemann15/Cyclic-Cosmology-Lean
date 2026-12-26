import Mathlib

/-!
# Stage 2: positive monodromy and quantitative Floquet bounds

Candidate Lean 4 / mathlib source for local kernel checking.
The algebra and interval-integral comparisons are proved here.
The ODE origin of a positive determinant-one monodromy, and the
logarithmic return identity, remain explicit hypotheses.
-/

open MeasureTheory

namespace CyclicFloquetBounds

/-- The roots of the characteristic polynomial of a determinant-one matrix. -/
noncomputable def plusMultiplier (T : ℝ) : ℝ := (T + Real.sqrt (T^2 - 4)) / 2
noncomputable def minusMultiplier (T : ℝ) : ℝ := (T - Real.sqrt (T^2 - 4)) / 2

theorem positiveTrace
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hdet : a*d - b*c = 1) :
    2 < a+d := by
  have hbc : 0 < b*c := mul_pos hb hc
  have had : 1 < a*d := by linarith
  by_contra! h
  have hprod : 0 ≤ (2 - (a+d)) * (2 + (a+d)) :=
    mul_nonneg (sub_nonneg.mpr h) (by positivity)
  nlinarith [sq_nonneg (a-d)]

theorem multiplier_gt_one (T : ℝ) (hT : 2 < T) :
    1 < plusMultiplier T := by
  unfold plusMultiplier
  have hs := Real.sqrt_nonneg (T^2 - 4)
  linarith

theorem multiplier_product (T : ℝ) (hT : 2 < T) :
    plusMultiplier T * minusMultiplier T = 1 := by
  have hd : 0 ≤ T^2 - 4 := by
    nlinarith [mul_pos (sub_pos.mpr hT) (show 0 < T+2 by linarith)]
  have hs := Real.sq_sqrt hd
  unfold plusMultiplier minusMultiplier
  nlinarith

theorem characteristic_roots (T : ℝ) (hT : 2 < T) :
    (plusMultiplier T)^2 - T * plusMultiplier T + 1 = 0 ∧
    (minusMultiplier T)^2 - T * minusMultiplier T + 1 = 0 := by
  have hd : 0 ≤ T^2 - 4 := by
    nlinarith [mul_pos (sub_pos.mpr hT) (show 0 < T+2 by linarith)]
  have hs := Real.sq_sqrt hd
  unfold plusMultiplier minusMultiplier
  constructor
  · nlinarith
  · nlinarith

/-- Positive reciprocal characteristic multipliers: a hyperbolic saddle. -/
theorem positiveDetOneMultipliers
    (a b c d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (hdet : a*d - b*c = 1) :
    0 < minusMultiplier (a+d) ∧ minusMultiplier (a+d) < 1 ∧
    1 < plusMultiplier (a+d) ∧
    plusMultiplier (a+d) * minusMultiplier (a+d) = 1 := by
  have hT := positiveTrace a b c d ha hb hc hd hdet
  have hp := multiplier_gt_one (a+d) hT
  have hprod := multiplier_product (a+d) hT
  have hp0 : 0 ≤ plusMultiplier (a+d) := by linarith
  have hm0 : 0 < minusMultiplier (a+d) := by
    by_contra! h
    have hn := mul_nonpos_of_nonneg_of_nonpos hp0 h
    linarith
  have hm1 : minusMultiplier (a+d) < 1 := by
    by_contra! h
    have hh := mul_le_mul_of_nonneg_left h hp0
    rw [mul_one, hprod] at hh
    linarith
  exact ⟨hm0, hm1, hp, hprod⟩

/-- Elementary AM-GM on strictly positive real numbers. -/
theorem twoSqrt_le_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (a*b) ≤ a+b := by
  have hs := Real.sq_sqrt (mul_pos ha hb).le
  have hs0 := Real.sqrt_nonneg (a*b)
  by_contra! h
  have hprod : 0 < (2 * Real.sqrt (a*b) - (a+b)) *
      (2 * Real.sqrt (a*b) + (a+b)) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  nlinarith [sq_nonneg (a-b)]

/-- Pointwise inequality for the four-dimensional rolling-scalar normal form. -/
theorem pointwiseFloquet (w R : ℝ) (hw : 0 < w) (hR : 0 < R) :
    2 * Real.sqrt (w+3) ≤ w*R + (1+3/w)/R := by
  have ha : 0 < w*R := mul_pos hw hR
  have hb : 0 < (1+3/w)/R := by positivity
  have hprod : (w*R) * ((1+3/w)/R) = w+3 := by
    field_simp [ne_of_gt hw, ne_of_gt hR] <;> ring
  simpa only [hprod] using twoSqrt_le_sum (w*R) ((1+3/w)/R) ha hb

/-- The same pointwise inequality in spatial dimension n ≥ 2. -/
theorem pointwiseFloquetN (n w R : ℝ) (hn : 2 ≤ n)
    (hw : 0 < w) (hR : 0 < R) :
    2 * Real.sqrt (n+(n-2)*w) ≤ w*R + (n-2+n/w)/R := by
  have hn0 : 0 < n := by linarith
  have hn2 : 0 ≤ n-2 := by linarith
  have ha : 0 < w*R := mul_pos hw hR
  have hb : 0 < (n-2+n/w)/R :=
    div_pos (add_pos_of_nonneg_of_pos hn2 (div_pos hn0 hw)) hR
  have hprod : (w*R) * ((n-2+n/w)/R) = n+(n-2)*w := by
    field_simp [ne_of_gt hw, ne_of_gt hR] <;> ring
  simpa only [hprod] using twoSqrt_le_sum (w*R) ((n-2+n/w)/R) ha hb

/-- The logarithmic growth integrand for the positive eigen-solution. -/
noncomputable def floquetIntegrand (w R : ℝ → ℝ) (t : ℝ) : ℝ :=
  w t * R t + (1 + 3 / w t) / R t

/-- Integral comparison under the explicit log-return identity. -/
theorem integralFloquetBound
    (L lam : ℝ) (w R : ℝ → ℝ) (hL : 0 ≤ L)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < w t)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < R t)
    (hi : IntervalIntegrable (floquetIntegrand w R) volume 0 L)
    (hs : IntervalIntegrable (fun t => Real.sqrt (w t+3)) volume 0 L)
    (hlog : 2 * Real.log lam =
      (∫ t in (0 : ℝ)..L, floquetIntegrand w R t)) :
    (∫ t in (0 : ℝ)..L, Real.sqrt (w t+3)) ≤ Real.log lam := by
  have hcmp : ∀ t ∈ Set.Icc (0 : ℝ) L,
      2 * Real.sqrt (w t+3) ≤ floquetIntegrand w R t := by
    intro t ht
    exact pointwiseFloquet (w t) (R t) (hw t ht) (hR t ht)
  have h := intervalIntegral.integral_mono_on hL
    (hs.const_mul (2 : ℝ)) hi hcmp
  rw [intervalIntegral.integral_const_mul, ← hlog] at h
  linarith

/-- A positive minimum of w improves the universal exponent strictly. -/
theorem uniformFloquetBound
    (L m lam : ℝ) (w R : ℝ → ℝ) (hL : 0 < L)
    (hm : 0 < m) (hlam : 0 < lam)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) L, m ≤ w t)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < R t)
    (hi : IntervalIntegrable (floquetIntegrand w R) volume 0 L)
    (hlog : 2 * Real.log lam =
      (∫ t in (0 : ℝ)..L, floquetIntegrand w R t)) :
    Real.exp (Real.sqrt 3 * L) <
      Real.exp (Real.sqrt (m+3) * L) ∧
    Real.exp (Real.sqrt (m+3) * L) ≤ lam := by
  have hcmp : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (fun _ : ℝ => 2 * Real.sqrt (m+3)) t ≤ floquetIntegrand w R t := by
    intro t ht
    have hw0 := lt_of_lt_of_le hm (hw t ht)
    have hs : Real.sqrt (m+3) ≤ Real.sqrt (w t+3) :=
      Real.sqrt_le_sqrt (by linarith [hw t ht])
    have hp := pointwiseFloquet (w t) (R t) hw0 (hR t ht)
    unfold floquetIntegrand
    linarith
  have hc : IntervalIntegrable
      (fun _ : ℝ => 2 * Real.sqrt (m+3)) volume 0 L :=
    intervalIntegrable_const
  have hint := intervalIntegral.integral_mono_on hL.le hc hi hcmp
  rw [intervalIntegral.integral_const, ← hlog] at hint
  simp only [sub_zero, smul_eq_mul] at hint
  have hbound : Real.sqrt (m+3) * L ≤ Real.log lam := by nlinarith
  have hs3 : (Real.sqrt (3 : ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hsm : (Real.sqrt (m+3))^2 = m+3 := Real.sq_sqrt (by positivity)
  have hs0 := Real.sqrt_nonneg (3 : ℝ)
  have hsm0 := Real.sqrt_nonneg (m+3)
  have hstrict : Real.sqrt (3 : ℝ) < Real.sqrt (m+3) := by
    by_contra! h
    have hp : 0 ≤ (Real.sqrt 3 - Real.sqrt (m+3)) *
        (Real.sqrt 3 + Real.sqrt (m+3)) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith
  constructor
  · exact Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hstrict hL)
  · calc
      Real.exp (Real.sqrt (m+3) * L) ≤ Real.exp (Real.log lam) :=
        Real.exp_le_exp.mpr hbound
      _ = lam := Real.exp_log hlam

/-- Direct universal strict growth corollary. -/
theorem strictFloquetBound
    (L m lam : ℝ) (w R : ℝ → ℝ) (hL : 0 < L)
    (hm : 0 < m) (hlam : 0 < lam)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) L, m ≤ w t)
    (hR : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < R t)
    (hi : IntervalIntegrable (floquetIntegrand w R) volume 0 L)
    (hlog : 2 * Real.log lam =
      (∫ t in (0 : ℝ)..L, floquetIntegrand w R t)) :
    Real.exp (Real.sqrt 3 * L) < lam := by
  obtain ⟨h1, h2⟩ := uniformFloquetBound L m lam w R hL hm hlam hw hR hi hlog
  exact lt_of_lt_of_le h1 h2

end CyclicFloquetBounds

#print axioms CyclicFloquetBounds.positiveDetOneMultipliers
#print axioms CyclicFloquetBounds.characteristic_roots
#print axioms CyclicFloquetBounds.pointwiseFloquet
#print axioms CyclicFloquetBounds.pointwiseFloquetN
#print axioms CyclicFloquetBounds.integralFloquetBound
#print axioms CyclicFloquetBounds.uniformFloquetBound
#print axioms CyclicFloquetBounds.strictFloquetBound
