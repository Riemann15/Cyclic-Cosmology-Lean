import Mathlib

/-! Stage 5A: self-contained assembly of previously audited Stage 3 and 4 lemmas.
New assembly and constant-coefficient basis theorems await kernel checking. -/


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



/-!
# Stage 4: positivity and determinant of the fundamental matrix

Candidate Lean 4 / mathlib source. The existence of two differentiable
fundamental solutions on a closed interval is an explicit hypothesis.
From those solutions, the positive matrix, determinant one, and positive
returning eigen-solution are derived, not assumed.
-/

open MeasureTheory

namespace CyclicMonodromy

/-- A real two-component off-diagonal linear differential system. -/
def Solves (L : ℝ) (p q Z Y : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Icc 0 L, HasDerivAt Z (p t * Y t) t) ∧
  (∀ t ∈ Set.Icc 0 L, HasDerivAt Y (q t * Z t) t)

/-- Mean-value monotonicity, with derivatives specified on the closed interval. -/
theorem monoIcc (L : ℝ) (f f' : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 L, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Set.Icc 0 L, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc 0 L) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 L)
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact hn t (interior_subset ht)

theorem strictMonoIcc (L : ℝ) (f f' : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 L, HasDerivAt f (f' t) t)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 < f' t) :
    StrictMonoOn f (Set.Icc 0 L) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := f') (convex_Icc 0 L)
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact hp t (interior_subset ht)

/-- A continuous initially positive component whose square cannot decrease
    never crosses zero. -/
theorem positiveOfSquareLower (L : ℝ) (f : ℝ → ℝ)
    (hf : ContinuousOn f (Set.Icc 0 L))
    (h0 : 0 < f 0)
    (hsq : ∀ t ∈ Set.Icc 0 L, (f 0)^2 ≤ (f t)^2) :
    ∀ t ∈ Set.Icc 0 L, 0 < f t := by
  intro t ht
  by_contra! h
  have hsub : Set.Icc (0 : ℝ) t ⊆ Set.Icc 0 L := by
    intro s hs
    exact ⟨hs.1, le_trans hs.2 ht.2⟩
  have hzero : (0 : ℝ) ∈ Set.Icc (f t) (f 0) := ⟨h, h0.le⟩
  obtain ⟨s, hs, hfs⟩ :=
    (intermediate_value_Icc' ht.1 (hf.mono hsub)) hzero
  have hlow := hsq s (hsub hs)
  rw [hfs] at hlow
  nlinarith [mul_pos h0 h0]

/-- The product ZY is nonnegative, by its nonnegative derivative. -/
theorem productNonnegative (L : ℝ) (p q Z Y : ℝ → ℝ)
    (hL : 0 ≤ L)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 < p t)
    (hq : ∀ t ∈ Set.Icc 0 L, 0 < q t)
    (hZ0 : 0 ≤ Z 0) (hY0 : 0 ≤ Y 0)
    (hsol : Solves L p q Z Y) :
    ∀ t ∈ Set.Icc 0 L, 0 ≤ Z t * Y t := by
  have hder : ∀ t ∈ Set.Icc 0 L,
      HasDerivAt (fun s => Z s * Y s)
        (p t * (Y t)^2 + q t * (Z t)^2) t := by
    intro t ht
    convert (hsol.1 t ht).mul (hsol.2 t ht) using 1 <;> ring
  have hmono := monoIcc L (fun s => Z s * Y s)
    (fun s => p s * (Y s)^2 + q s * (Z s)^2) hder (by
      intro t ht
      exact add_nonneg (mul_nonneg (hp t ht).le (sq_nonneg _))
        (mul_nonneg (hq t ht).le (sq_nonneg _)))
  intro t ht
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
  exact le_trans (mul_nonneg hZ0 hY0) (hmono h0 ht ht.1)

/-- Initially positive Z stays positive; initially nonnegative Y becomes
    strictly positive at every positive time. -/
theorem positiveFirst (L : ℝ) (p q Z Y : ℝ → ℝ)
    (hL : 0 ≤ L)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 < p t)
    (hq : ∀ t ∈ Set.Icc 0 L, 0 < q t)
    (hZ0 : 0 < Z 0) (hY0 : 0 ≤ Y 0)
    (hsol : Solves L p q Z Y) :
    (∀ t ∈ Set.Icc 0 L, 0 < Z t) ∧
    (∀ t ∈ Set.Icc 0 L, 0 < t → 0 < Y t) := by
  have hprod := productNonnegative L p q Z Y hL hp hq hZ0.le hY0 hsol
  have hder : ∀ t ∈ Set.Icc 0 L,
      HasDerivAt (fun s => Z s * Z s) (2 * p t * (Z t * Y t)) t := by
    intro t ht
    convert (hsol.1 t ht).mul (hsol.1 t ht) using 1 <;> ring
  have hmono := monoIcc L (fun s => Z s * Z s)
    (fun s => 2 * p s * (Z s * Y s)) hder (by
      intro t ht
      exact mul_nonneg (mul_nonneg (by norm_num) (hp t ht).le) (hprod t ht))
  have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
  have hsq : ∀ t ∈ Set.Icc 0 L, (Z 0)^2 ≤ (Z t)^2 := by
    intro t ht
    simpa only [pow_two] using hmono h0 ht ht.1
  have hZc : ContinuousOn Z (Set.Icc 0 L) := by
    intro t ht
    exact (hsol.1 t ht).continuousAt.continuousWithinAt
  have hZpos := positiveOfSquareLower L Z hZc hZ0 hsq
  have hYmono := strictMonoIcc L Y (fun t => q t * Z t) hsol.2 (by
    intro t ht
    exact mul_pos (hq t ht) (hZpos t ht))
  refine ⟨hZpos, ?_⟩
  intro t ht ht0
  exact lt_of_le_of_lt hY0 (hYmono h0 ht ht0)

/-- Strict positivity of the two basis solutions at every positive time. -/
theorem fundamentalPositive (L : ℝ) (p q Z1 Y1 Z2 Y2 : ℝ → ℝ)
    (hL : 0 ≤ L)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 < p t)
    (hq : ∀ t ∈ Set.Icc 0 L, 0 < q t)
    (h1 : Solves L p q Z1 Y1) (h2 : Solves L p q Z2 Y2)
    (hz1 : Z1 0 = 1) (hy1 : Y1 0 = 0)
    (hz2 : Z2 0 = 0) (hy2 : Y2 0 = 1) :
    ∀ t ∈ Set.Icc 0 L, 0 < t →
      0 < Z1 t ∧ 0 < Z2 t ∧ 0 < Y1 t ∧ 0 < Y2 t := by
  have hA := positiveFirst L p q Z1 Y1 hL hp hq
    (by simp [hz1]) (by simp [hy1]) h1
  have hswap : Solves L q p Y2 Z2 := ⟨h2.2, h2.1⟩
  have hB := positiveFirst L q p Y2 Z2 hL hq hp
    (by simp [hy2]) (by simp [hz2]) hswap
  intro t ht ht0
  exact ⟨hA.1 t ht, hB.2 t ht ht0, hA.2 t ht ht0, hB.1 t ht⟩

/-- Trace-zero system: the determinant (Wronskian) has derivative zero. -/
theorem wronskianDerivative (L : ℝ) (p q Z1 Y1 Z2 Y2 : ℝ → ℝ)
    (h1 : Solves L p q Z1 Y1) (h2 : Solves L p q Z2 Y2)
    (t : ℝ) (ht : t ∈ Set.Icc 0 L) :
    HasDerivAt (fun s => Z1 s * Y2 s - Z2 s * Y1 s) 0 t := by
  convert ((h1.1 t ht).mul (h2.2 t ht)).sub
    ((h2.1 t ht).mul (h1.2 t ht)) using 1 <;> ring

/-- The identity initial matrix has determinant one at the return time. -/
theorem determinantOne (L : ℝ) (p q Z1 Y1 Z2 Y2 : ℝ → ℝ)
    (hL : 0 ≤ L)
    (h1 : Solves L p q Z1 Y1) (h2 : Solves L p q Z2 Y2)
    (hz1 : Z1 0 = 1) (hy1 : Y1 0 = 0)
    (hz2 : Z2 0 = 0) (hy2 : Y2 0 = 1) :
    Z1 L * Y2 L - Z2 L * Y1 L = 1 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) L,
      HasDerivAt (fun s => Z1 s * Y2 s - Z2 s * Y1 s)
        ((fun _ : ℝ => (0 : ℝ)) t) t := by
    intro t ht
    rw [Set.uIcc_of_le hL] at ht
    exact wronskianDerivative L p q Z1 Y1 Z2 Y2 h1 h2 t ht
  have hi : IntervalIntegrable (fun _ : ℝ => (0 : ℝ)) volume 0 L :=
    intervalIntegrable_const
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  change (∫ t in (0 : ℝ)..L, (0 : ℝ)) =
    (Z1 L * Y2 L - Z2 L * Y1 L) -
      (Z1 0 * Y2 0 - Z2 0 * Y1 0) at h
  simp [hz1, hy1, hz2, hy2] at h
  linarith

noncomputable def growingMultiplier (a d : ℝ) : ℝ :=
  (a+d + Real.sqrt ((a+d)^2-4))/2

/-- Explicit positive eigenvector of a positive determinant-one 2x2 matrix. -/
theorem positiveEigenpair (a b c d : ℝ)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hdet : a*d-b*c = 1) :
    ∃ lam x y : ℝ, 1 < lam ∧ 0 < x ∧ 0 < y ∧
      a*x+b*y = lam*x ∧ c*x+d*y = lam*y := by
  have hbc : 0 < b*c := mul_pos hb hc
  have had : 1 < a*d := by linarith
  have hT : 2 < a+d := by
    by_contra! h
    have hprod : 0 ≤ (2-(a+d))*(2+(a+d)) :=
      mul_nonneg (sub_nonneg.mpr h) (by positivity)
    nlinarith [sq_nonneg (a-d)]
  have hdisc : 0 ≤ (a+d)^2-4 := by
    nlinarith [mul_pos (sub_pos.mpr hT) (show 0 < a+d+2 by linarith)]
  have hs := Real.sq_sqrt hdisc
  have hs0 := Real.sqrt_nonneg ((a+d)^2-4)
  have hgt : a-d < Real.sqrt ((a+d)^2-4) := by
    by_contra! h
    have hprod : 0 ≤ (a-d-Real.sqrt ((a+d)^2-4)) *
        (a-d+Real.sqrt ((a+d)^2-4)) :=
      mul_nonneg (sub_nonneg.mpr h) (by linarith)
    nlinarith
  let lam := growingMultiplier a d
  have hA : 1 < lam := by
    dsimp [lam, growingMultiplier]
    linarith
  have hB : 0 < lam-a := by
    dsimp [lam, growingMultiplier]
    linarith
  have hpoly : lam^2-(a+d)*lam+1 = 0 := by
    dsimp [lam, growingMultiplier]
    nlinarith
  refine ⟨lam, b, lam-a, hA, hb, hB, ?_, ?_⟩
  · ring
  · nlinarith

/-- Linear combinations remain solutions of the same system. -/
theorem linearCombination (L x y : ℝ) (p q Z1 Y1 Z2 Y2 : ℝ → ℝ)
    (h1 : Solves L p q Z1 Y1) (h2 : Solves L p q Z2 Y2) :
    Solves L p q (fun t => x*Z1 t+y*Z2 t)
      (fun t => x*Y1 t+y*Y2 t) := by
  constructor
  · intro t ht
    convert (((h1.1 t ht).const_mul x).add ((h2.1 t ht).const_mul y))
      using 1 <;> ring
  · intro t ht
    convert (((h1.2 t ht).const_mul x).add ((h2.2 t ht).const_mul y))
      using 1 <;> ring

/-- The growing positive returning ODE solution is constructed from
    two normalized fundamental solutions (whose existence is assumed). -/
theorem positiveReturningSolution
    (L : ℝ) (p q Z1 Y1 Z2 Y2 : ℝ → ℝ)
    (hL : 0 < L)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 < p t)
    (hq : ∀ t ∈ Set.Icc 0 L, 0 < q t)
    (h1 : Solves L p q Z1 Y1) (h2 : Solves L p q Z2 Y2)
    (hz1 : Z1 0 = 1) (hy1 : Y1 0 = 0)
    (hz2 : Z2 0 = 0) (hy2 : Y2 0 = 1) :
    ∃ (lam : ℝ) (Z Y : ℝ → ℝ),
      1 < lam ∧ Solves L p q Z Y ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Z t) ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Y t) ∧
      Z L = lam * Z 0 ∧ Y L = lam * Y 0 := by
  have hall := fundamentalPositive L p q Z1 Y1 Z2 Y2 hL.le
    hp hq h1 h2 hz1 hy1 hz2 hy2
  have hLm : L ∈ Set.Icc 0 L := ⟨hL.le, le_rfl⟩
  obtain ⟨ha, hb, hc, hd⟩ := hall L hLm hL
  have hdet := determinantOne L p q Z1 Y1 Z2 Y2 hL.le
    h1 h2 hz1 hy1 hz2 hy2
  obtain ⟨lam, x, y, hlam, hx, hy, he1, he2⟩ :=
    positiveEigenpair (Z1 L) (Z2 L) (Y1 L) (Y2 L) ha hb hc hd hdet
  refine ⟨lam, (fun t => x*Z1 t+y*Z2 t), (fun t => x*Y1 t+y*Y2 t),
    hlam, linearCombination L x y p q Z1 Y1 Z2 Y2 h1 h2, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      simp [hz1, hz2, hx]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      obtain ⟨hA, hB, _, _⟩ := hall t ht htpos
      exact add_pos (mul_pos hx hA) (mul_pos hy hB)
  · intro t ht
    by_cases ht0 : t = 0
    · subst t
      simp [hy1, hy2, hy]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      obtain ⟨_, _, hC, hD⟩ := hall t ht htpos
      exact add_pos (mul_pos hx hC) (mul_pos hy hD)
  · simp only [hz1, hz2, mul_one, mul_zero, add_zero]
    nlinarith [he1]
  · simp only [hy1, hy2, mul_one, mul_zero, zero_add]
    nlinarith [he2]

end CyclicMonodromy


namespace CyclicFloquetAssembly

open CyclicMonodromy

/-- Complete conditional assembly: given normalized fundamental solutions,
    construct the positive returning eigen-solution and derive its two
    quantitative Floquet estimates. -/
theorem fundamentalFloquetBound
    (L : ℝ) (w Z1 Y1 Z2 Y2 : ℝ → ℝ)
    (hL : 0 < L)
    (hwc : ContinuousOn w (Set.Icc 0 L))
    (hw : ∀ t ∈ Set.Icc 0 L, 0 < w t)
    (h1 : Solves L w (fun t => 1+3/w t) Z1 Y1)
    (h2 : Solves L w (fun t => 1+3/w t) Z2 Y2)
    (hz1 : Z1 0 = 1) (hy1 : Y1 0 = 0)
    (hz2 : Z2 0 = 0) (hy2 : Y2 0 = 1) :
    ∃ (lam : ℝ) (Z Y : ℝ → ℝ),
      1 < lam ∧ Solves L w (fun t => 1+3/w t) Z Y ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Z t) ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Y t) ∧
      Z L = lam*Z 0 ∧ Y L = lam*Y 0 ∧
      Real.exp (∫ t in (0 : ℝ)..L, Real.sqrt (w t+3)) ≤ lam ∧
      Real.exp (Real.sqrt 3 * L) < lam := by
  have hq : ∀ t ∈ Set.Icc 0 L, 0 < 1+3/w t := by
    intro t ht
    have hwt := hw t ht
    positivity
  obtain ⟨lam, Z, Y, hlam, hsol, hz, hy, hZret, hYret⟩ :=
    positiveReturningSolution L w (fun t => 1+3/w t) Z1 Y1 Z2 Y2
      hL hw hq h1 h2 hz1 hy1 hz2 hy2
  obtain ⟨hbound, hstrict⟩ :=
    CyclicFloquetReturn.positiveReturnGrowth L lam w Z Y hL hwc hw
      hz hy hsol.1 hsol.2 hZret hYret
  exact ⟨lam, Z, Y, hlam, hsol, hz, hy, hZret, hYret, hbound, hstrict⟩

/-- An explicit normalized basis for any constant coefficient w=k>0.
    This proves genuine existence for this special case. -/
theorem constantFundamentalBasis (L k : ℝ) (hk : 0 < k) :
    ∃ Z1 Y1 Z2 Y2 : ℝ → ℝ,
      Solves L (fun _ => k) (fun _ => 1+3/k) Z1 Y1 ∧
      Solves L (fun _ => k) (fun _ => 1+3/k) Z2 Y2 ∧
      Z1 0 = 1 ∧ Y1 0 = 0 ∧ Z2 0 = 0 ∧ Y2 0 = 1 := by
  let omega : ℝ := Real.sqrt (k+3)
  have homega : 0 < omega := by
    dsimp [omega]
    positivity
  have hsquare : omega^2 = k+3 :=
    Real.sq_sqrt (by positivity)
  let C : ℝ → ℝ := fun t => Real.cosh (omega*t)
  let S : ℝ → ℝ := fun t => Real.sinh (omega*t)
  let A : ℝ := omega/k
  let B : ℝ := k/omega
  have hC (t : ℝ) : HasDerivAt C (omega*S t) t := by
    simpa [C, S, mul_comm] using
      ((hasDerivAt_id t).const_mul omega).cosh
  have hS (t : ℝ) : HasDerivAt S (omega*C t) t := by
    simpa [C, S, mul_comm] using
      ((hasDerivAt_id t).const_mul omega).sinh
  have hka : k*A = omega := by
    dsimp [A]
    field_simp [ne_of_gt hk] <;> ring
  have hAomega : A*omega = 1+3/k := by
    dsimp [A]
    calc
      omega/k*omega = omega^2/k := by ring
      _ = (k+3)/k := by rw [hsquare]
      _ = 1+3/k := by field_simp [ne_of_gt hk] <;> ring
  have hBomega : B*omega = k := by
    dsimp [B]
    field_simp [ne_of_gt homega] <;> ring
  have hqB : (1+3/k)*B = omega := by
    rw [← hAomega]
    dsimp [A, B]
    field_simp [ne_of_gt hk, ne_of_gt homega] <;> ring
  have hfirst : Solves L (fun _ => k) (fun _ => 1+3/k)
      C (fun t => A*S t) := by
    constructor
    · intro t ht
      change HasDerivAt C (k*(A*S t)) t
      rw [← mul_assoc, hka]
      exact hC t
    · intro t ht
      change HasDerivAt (fun s => A*S s) ((1+3/k)*C t) t
      have hd := (hS t).const_mul A
      rw [← mul_assoc, hAomega] at hd
      exact hd
  have hsecond : Solves L (fun _ => k) (fun _ => 1+3/k)
      (fun t => B*S t) C := by
    constructor
    · intro t ht
      change HasDerivAt (fun s => B*S s) (k*C t) t
      have hd := (hS t).const_mul B
      rw [← mul_assoc, hBomega] at hd
      exact hd
    · intro t ht
      change HasDerivAt C ((1+3/k)*(B*S t)) t
      rw [← mul_assoc, hqB]
      exact hC t
  refine ⟨C, (fun t => A*S t), (fun t => B*S t), C,
    hfirst, hsecond, ?_, ?_, ?_, ?_⟩
  · simp [C]
  · simp [S]
  · simp [S]
  · simp [C]

/-- Non-vacuity: for w=k>0 a positive returning solution and growth
    bound exist without assuming the fundamental basis. -/
theorem constantCoefficientGrowth (L k : ℝ) (hL : 0 < L) (hk : 0 < k) :
    ∃ (lam : ℝ) (Z Y : ℝ → ℝ),
      1 < lam ∧ Solves L (fun _ => k) (fun _ => 1+3/k) Z Y ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Z t) ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Y t) ∧
      Z L = lam*Z 0 ∧ Y L = lam*Y 0 ∧
      Real.exp (Real.sqrt (k+3)*L) ≤ lam ∧
      Real.exp (Real.sqrt 3*L) < lam := by
  obtain ⟨Z1, Y1, Z2, Y2, h1, h2, hz1, hy1, hz2, hy2⟩ :=
    constantFundamentalBasis L k hk
  obtain ⟨lam, Z, Y, hlam, hsol, hz, hy, hZret, hYret, hb, hs⟩ :=
    fundamentalFloquetBound L (fun _ => k) Z1 Y1 Z2 Y2 hL
      continuousOn_const (fun _ _ => hk) h1 h2 hz1 hy1 hz2 hy2
  have heq : (∫ t in (0 : ℝ)..L, Real.sqrt (k+3)) =
      Real.sqrt (k+3)*L := by
    rw [intervalIntegral.integral_const]
    simp [smul_eq_mul, mul_comm]
  change Real.exp (∫ t in (0 : ℝ)..L, Real.sqrt (k+3)) ≤ lam at hb
  rw [heq] at hb
  exact ⟨lam, Z, Y, hlam, hsol, hz, hy, hZret, hYret, hb, hs⟩

end CyclicFloquetAssembly

#print axioms CyclicFloquetAssembly.fundamentalFloquetBound
#print axioms CyclicFloquetAssembly.constantFundamentalBasis
#print axioms CyclicFloquetAssembly.constantCoefficientGrowth
