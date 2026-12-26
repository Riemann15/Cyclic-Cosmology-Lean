import Mathlib

/-!
# Stage 3: differential-to-integral Floquet growth

Candidate Lean 4 / mathlib source for external kernel checking.
This file derives the logarithmic identity and growth from an explicit
positive solution of the two-dimensional normal form. Existence of such
an eigen-solution and positivity of the monodromy itself are not asserted.
-/

open MeasureTheory

namespace CyclicFloquetReturn

noncomputable def returnIntegrand (w Z Y : ℝ → ℝ) (t : ℝ) : ℝ :=
  (w t * Y t) / Z t + ((1 + 3 / w t) * Z t) / Y t

/-- The derivative of the logarithmic product follows from the ODE. -/
theorem logProductDerivative
    (w Z Y : ℝ → ℝ) (t : ℝ)
    (hz : 0 < Z t) (hy : 0 < Y t)
    (hZ : HasDerivAt Z (w t * Y t) t)
    (hY : HasDerivAt Y ((1 + 3 / w t) * Z t) t) :
    HasDerivAt (fun s => Real.log (Z s) + Real.log (Y s))
      (returnIntegrand w Z Y t) t := by
  exact (hZ.log (ne_of_gt hz)).add (hY.log (ne_of_gt hy))

/-- Continuous positive coefficients and components give integrability. -/
theorem returnIntegrable
    (L : ℝ) (w Z Y : ℝ → ℝ) (hL : 0 ≤ L)
    (hwc : ContinuousOn w (Set.Icc 0 L))
    (hZc : ContinuousOn Z (Set.Icc 0 L))
    (hYc : ContinuousOn Y (Set.Icc 0 L))
    (hw : ∀ t ∈ Set.Icc 0 L, 0 < w t)
    (hz : ∀ t ∈ Set.Icc 0 L, 0 < Z t)
    (hy : ∀ t ∈ Set.Icc 0 L, 0 < Y t) :
    IntervalIntegrable (returnIntegrand w Z Y) volume 0 L := by
  have h1 : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Set.Icc 0 L) :=
    continuousOn_const
  have h3 : ContinuousOn (fun _ : ℝ => (3 : ℝ)) (Set.Icc 0 L) :=
    continuousOn_const
  have hq : ContinuousOn (fun t => 1 + 3 / w t) (Set.Icc 0 L) :=
    h1.add (h3.div hwc (fun t ht => ne_of_gt (hw t ht)))
  have hleft : ContinuousOn (fun t => w t * Y t / Z t) (Set.Icc 0 L) :=
    (hwc.mul hYc).div hZc (fun t ht => ne_of_gt (hz t ht))
  have hright : ContinuousOn
      (fun t => (1 + 3 / w t) * Z t / Y t) (Set.Icc 0 L) :=
    (hq.mul hZc).div hYc (fun t ht => ne_of_gt (hy t ht))
  exact ContinuousOn.intervalIntegrable_of_Icc hL (hleft.add hright)

/-- A positive periodic-ray return has a positive multiplier. -/
theorem returnMultiplierPositive (L lam : ℝ) (Z : ℝ → ℝ)
    (hZ0 : 0 < Z 0) (hZL : 0 < Z L)
    (hret : Z L = lam * Z 0) : 0 < lam := by
  by_contra! h
  have hn : lam * Z 0 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg h hZ0.le
  linarith

/-- Derivation of the log-return identity from the ODE and endpoint return. -/
theorem logReturnIdentity
    (L lam : ℝ) (w Z Y : ℝ → ℝ) (hL : 0 ≤ L)
    (hz : ∀ t ∈ Set.Icc 0 L, 0 < Z t)
    (hy : ∀ t ∈ Set.Icc 0 L, 0 < Y t)
    (hZ : ∀ t ∈ Set.Icc 0 L, HasDerivAt Z (w t * Y t) t)
    (hY : ∀ t ∈ Set.Icc 0 L, HasDerivAt Y ((1 + 3 / w t) * Z t) t)
    (hZret : Z L = lam * Z 0) (hYret : Y L = lam * Y 0)
    (hi : IntervalIntegrable (returnIntegrand w Z Y) volume 0 L) :
    2 * Real.log lam = (∫ t in (0 : ℝ)..L, returnIntegrand w Z Y t) := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
  have hLmem : L ∈ Set.Icc 0 L := ⟨hL, le_rfl⟩
  have hlam := returnMultiplierPositive L lam Z (hz 0 h0) (hz L hLmem) hZret
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun s => Real.log (Z s) + Real.log (Y s))
        (returnIntegrand w Z Y t) t := by
    intro t ht
    rw [Set.uIcc_of_le hL] at ht
    exact logProductDerivative w Z Y t (hz t ht) (hy t ht) (hZ t ht) (hY t ht)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have hZlog : Real.log (Z L) = Real.log lam + Real.log (Z 0) := by
    rw [hZret, Real.log_mul (ne_of_gt hlam) (ne_of_gt (hz 0 h0))]
  have hYlog : Real.log (Y L) = Real.log lam + Real.log (Y 0) := by
    rw [hYret, Real.log_mul (ne_of_gt hlam) (ne_of_gt (hy 0 h0))]
  change (∫ t in (0 : ℝ)..L, returnIntegrand w Z Y t) =
    (Real.log (Z L) + Real.log (Y L)) -
    (Real.log (Z 0) + Real.log (Y 0)) at hFTC
  rw [hZlog, hYlog] at hFTC
  linarith

/-- The positive minimum of a continuous positive coefficient on one period. -/
theorem positiveMinimum (L : ℝ) (w : ℝ → ℝ) (hL : 0 ≤ L)
    (hwc : ContinuousOn w (Set.Icc 0 L))
    (hw : ∀ t ∈ Set.Icc 0 L, 0 < w t) :
    ∃ m : ℝ, 0 < m ∧ ∀ t ∈ Set.Icc 0 L, m ≤ w t := by
  have hne : (Set.Icc (0 : ℝ) L).Nonempty := ⟨0, ⟨le_rfl, hL⟩⟩
  obtain ⟨t, ht, hmin⟩ := isCompact_Icc.exists_isMinOn hne hwc
  exact ⟨w t, hw t ht, isMinOn_iff.mp hmin⟩

/-- Positive AM-GM (same algebra as the Stage 2 certificate). -/
theorem twoSqrt_le_sum (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (a*b) ≤ a+b := by
  have hs := Real.sq_sqrt (mul_pos ha hb).le
  have hs0 := Real.sqrt_nonneg (a*b)
  by_contra! h
  have hprod : 0 < (2 * Real.sqrt (a*b) - (a+b)) *
      (2 * Real.sqrt (a*b) + (a+b)) :=
    mul_pos (sub_pos.mpr h) (by positivity)
  nlinarith [sq_nonneg (a-b)]

/-- Pointwise growth directly in the two positive solution components. -/
theorem pointwiseGrowth (w z y : ℝ) (hw : 0 < w)
    (hz : 0 < z) (hy : 0 < y) :
    2 * Real.sqrt (w+3) ≤ (w*y)/z + ((1+3/w)*z)/y := by
  have ha : 0 < (w*y)/z := by positivity
  have hb : 0 < ((1+3/w)*z)/y := by positivity
  have hprod : ((w*y)/z) * (((1+3/w)*z)/y) = w+3 := by
    field_simp [ne_of_gt hw, ne_of_gt hz, ne_of_gt hy] <;> ring
  simpa only [hprod] using twoSqrt_le_sum ((w*y)/z) (((1+3/w)*z)/y) ha hb

/-- The derivative-to-growth theorem:
    positivity and endpoint conditions are explicit;
    integrability, the log identity and the uniform minimum are derived. -/
theorem positiveReturnGrowth
    (L lam : ℝ) (w Z Y : ℝ → ℝ) (hL : 0 < L)
    (hwc : ContinuousOn w (Set.Icc 0 L))
    (hw : ∀ t ∈ Set.Icc 0 L, 0 < w t)
    (hz : ∀ t ∈ Set.Icc 0 L, 0 < Z t)
    (hy : ∀ t ∈ Set.Icc 0 L, 0 < Y t)
    (hZ : ∀ t ∈ Set.Icc 0 L, HasDerivAt Z (w t * Y t) t)
    (hY : ∀ t ∈ Set.Icc 0 L, HasDerivAt Y ((1 + 3 / w t) * Z t) t)
    (hZret : Z L = lam * Z 0) (hYret : Y L = lam * Y 0) :
    Real.exp (∫ t in (0 : ℝ)..L, Real.sqrt (w t+3)) ≤ lam ∧
    Real.exp (Real.sqrt 3 * L) < lam := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
  have hLmem : L ∈ Set.Icc 0 L := ⟨hL.le, le_rfl⟩
  have hlam := returnMultiplierPositive L lam Z (hz 0 h0) (hz L hLmem) hZret
  have hZc : ContinuousOn Z (Set.Icc 0 L) := by
    intro t ht
    exact (hZ t ht).continuousAt.continuousWithinAt
  have hYc : ContinuousOn Y (Set.Icc 0 L) := by
    intro t ht
    exact (hY t ht).continuousAt.continuousWithinAt
  have hi := returnIntegrable L w Z Y hL.le hwc hZc hYc hw hz hy
  have hlog := logReturnIdentity L lam w Z Y hL.le hz hy hZ hY hZret hYret hi
  have hsc : ContinuousOn (fun t => Real.sqrt (w t+3)) (Set.Icc 0 L) :=
    Real.continuous_sqrt.comp_continuousOn (hwc.add continuousOn_const)
  have hs : IntervalIntegrable (fun t => Real.sqrt (w t+3)) volume 0 L :=
    ContinuousOn.intervalIntegrable_of_Icc hL.le hsc
  have hcmp : ∀ t ∈ Set.Icc (0 : ℝ) L,
      2 * Real.sqrt (w t+3) ≤ returnIntegrand w Z Y t := by
    intro t ht
    exact pointwiseGrowth (w t) (Z t) (Y t) (hw t ht) (hz t ht) (hy t ht)
  have hint := intervalIntegral.integral_mono_on hL.le
    (hs.const_mul (2 : ℝ)) hi hcmp
  rw [intervalIntegral.integral_const_mul, ← hlog] at hint
  have hbound : (∫ t in (0 : ℝ)..L, Real.sqrt (w t+3)) ≤ Real.log lam := by
    linarith
  obtain ⟨m, hm, hmin⟩ := positiveMinimum L w hL.le hwc hw
  have hc : IntervalIntegrable (fun _ : ℝ => Real.sqrt (m+3)) volume 0 L :=
    intervalIntegrable_const
  have hrootcmp : ∀ t ∈ Set.Icc (0 : ℝ) L,
      (fun _ : ℝ => Real.sqrt (m+3)) t ≤ Real.sqrt (w t+3) := by
    intro t ht
    exact Real.sqrt_le_sqrt (by linarith [hmin t ht])
  have hminint := intervalIntegral.integral_mono_on hL.le hc hs hrootcmp
  rw [intervalIntegral.integral_const] at hminint
  simp only [sub_zero, smul_eq_mul] at hminint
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
  have hminlog : Real.sqrt (m+3) * L ≤ Real.log lam := by
    calc
      Real.sqrt (m+3) * L = L * Real.sqrt (m+3) := mul_comm _ _
      _ ≤ (∫ t in (0 : ℝ)..L, Real.sqrt (w t+3)) := hminint
      _ ≤ Real.log lam := hbound
  have hstrictLog : Real.sqrt 3 * L < Real.log lam :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_right hstrict hL) hminlog
  constructor
  · calc
      Real.exp (∫ t in (0 : ℝ)..L, Real.sqrt (w t+3)) ≤ Real.exp (Real.log lam) :=
        Real.exp_le_exp.mpr hbound
      _ = lam := Real.exp_log hlam
  · calc
      Real.exp (Real.sqrt 3 * L) < Real.exp (Real.log lam) :=
        Real.exp_lt_exp.mpr hstrictLog
      _ = lam := Real.exp_log hlam

end CyclicFloquetReturn

#print axioms CyclicFloquetReturn.logProductDerivative
#print axioms CyclicFloquetReturn.returnIntegrable
#print axioms CyclicFloquetReturn.returnMultiplierPositive
#print axioms CyclicFloquetReturn.logReturnIdentity
#print axioms CyclicFloquetReturn.positiveMinimum
#print axioms CyclicFloquetReturn.pointwiseGrowth
#print axioms CyclicFloquetReturn.positiveReturnGrowth
