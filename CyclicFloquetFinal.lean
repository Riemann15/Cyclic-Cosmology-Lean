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



/-!
# Stage 5B: bounded damped system and removal of clipping

Candidate source. This module proves a priori energy control and shows
that a solution of the bounded, clipped auxiliary system with initial
energy at most 1 gives a solution of the original linear system.
The last theorems apply Picard-Lindelöf on a larger interval to
construct the auxiliary solution and recover normalized basis solutions.
-/

open scoped NNReal

namespace CyclicDamping

noncomputable def clip (x : ℝ) : ℝ := max (-1) (min 1 x)

theorem clip_eq (x : ℝ) (hlo : -1 ≤ x) (hhi : x ≤ 1) :
    clip x = x := by
  simp [clip, min_eq_right hhi, max_eq_right hlo]

theorem clip_abs (x : ℝ) : |clip x| = min 1 |x| := by
  by_cases hlo : x ≤ -1
  · have hhi : x ≤ 1 := by linarith
    have hn : x ≤ 0 := by linarith
    have hab : 1 ≤ -x := by linarith
    rw [clip, min_eq_right hhi, max_eq_left hlo, abs_of_nonpos hn,
      min_eq_left hab]
    norm_num
  · by_cases hhi : 1 ≤ x
    · have hn : 0 ≤ x := by linarith
      rw [clip, min_eq_left hhi, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
        abs_of_nonneg hn, min_eq_left hhi]
      norm_num
    · have hl : -1 ≤ x := by linarith
      have hh : x ≤ 1 := by linarith
      rw [clip_eq x hl hh, min_eq_right (abs_le.mpr ⟨hl, hh⟩)]

theorem clip_abs_le (x : ℝ) : |clip x| ≤ 1 := by
  rw [clip_abs]
  exact min_le_left _ _

theorem clip_product (x : ℝ) : x * clip x = |x| * |clip x| := by
  rcases le_total 0 x with hx | hx
  · have hc : 0 ≤ clip x := by
      unfold clip
      exact le_trans (le_min (by norm_num) hx) (le_max_right _ _)
    rw [abs_of_nonneg hx, abs_of_nonneg hc]
  · have hc : clip x ≤ 0 := by
      unfold clip
      exact max_le (by norm_num) (le_trans (min_le_right _ _) hx)
    rw [abs_of_nonpos hx, abs_of_nonpos hc]
    ring

/-- Monotone absolute clipping implies the rearrangement inequality. -/
theorem clip_cross (x y : ℝ) :
    |x| * |clip y| + |y| * |clip x| ≤
    |x| * |clip x| + |y| * |clip y| := by
  have h : 0 ≤ (|x|-|y|)*(|clip x|-|clip y|) := by
    rcases le_total |x| |y| with hxy | hyx
    · apply mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hxy)
      rw [clip_abs, clip_abs]
      exact sub_nonpos.mpr (min_le_min_left 1 hxy)
    · apply mul_nonneg (sub_nonneg.mpr hyx)
      rw [clip_abs, clip_abs]
      exact sub_nonneg.mpr (min_le_min_left 1 hyx)
  nlinarith

/-- Dissipation for every state, not only states inside the clipping region. -/
theorem clippedDissipation (M p q x y : ℝ)
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpM : p ≤ M) (hqM : q ≤ M) :
    x*(p*clip y-M*clip x) + y*(q*clip x-M*clip y) ≤ 0 := by
  have hxy : x*clip y ≤ |x| * |clip y| := by
    simpa only [abs_mul] using le_abs_self (x*clip y)
  have hyx : y*clip x ≤ |y| * |clip x| := by
    simpa only [abs_mul] using le_abs_self (y*clip x)
  have hp' : p*(x*clip y) ≤ M*(|x| * |clip y|) :=
    le_trans (mul_le_mul_of_nonneg_left hxy hp)
      (mul_le_mul_of_nonneg_right hpM (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  have hq' : q*(y*clip x) ≤ M*(|y| * |clip x|) :=
    le_trans (mul_le_mul_of_nonneg_left hyx hq)
      (mul_le_mul_of_nonneg_right hqM (mul_nonneg (abs_nonneg _) (abs_nonneg _)))
  calc
    x*(p*clip y-M*clip x) + y*(q*clip x-M*clip y) =
      p*(x*clip y)+q*(y*clip x)-M*(x*clip x+y*clip y) := by ring
    _ ≤ M*(|x| * |clip y|)+M*(|y| * |clip x|)-M*(x*clip x+y*clip y) := by
      nlinarith [hp', hq']
    _ ≤ 0 := by
      rw [clip_product x, clip_product y]
      have h := mul_le_mul_of_nonneg_left (clip_cross x y) hM
      nlinarith

/-- Clipping is globally 1-Lipschitz. -/
theorem clipLipschitz : LipschitzWith 1 clip := by
  have hid : LipschitzWith 1 (id : ℝ → ℝ) := LipschitzWith.id
  exact (hid.const_min 1).const_max (-1)

noncomputable def field (M p q : ℝ) (u : ℝ × ℝ) : ℝ × ℝ :=
  (p*clip u.2-M*clip u.1, q*clip u.1-M*clip u.2)

/-- The auxiliary vector field is bounded independently of the state. -/
theorem clippedFieldBound (M p q : ℝ) (u : ℝ × ℝ)
    (hM : 0 ≤ M) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpM : p ≤ M) (hqM : q ≤ M) :
    ‖field M p q u‖ ≤ 2*M := by
  have bound (a x y : ℝ) (ha : 0 ≤ a) (haM : a ≤ M) :
      |a*clip x-M*clip y| ≤ 2*M := by
    have h1 : a* |clip x| ≤ M := by
      have h := mul_le_mul_of_nonneg_left (clip_abs_le x) ha
      linarith
    have h2 : M* |clip y| ≤ M := by
      have h := mul_le_mul_of_nonneg_left (clip_abs_le y) hM
      linarith
    calc
      |a*clip x-M*clip y| ≤ |a*clip x|+|M*clip y| := by
        simpa using (abs_sub_le (a*clip x) 0 (M*clip y))
      _ = a* |clip x|+M* |clip y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hM]
      _ ≤ 2*M := by linarith
  rw [Prod.norm_def, max_le_iff]
  constructor
  · change ‖p*clip u.2-M*clip u.1‖ ≤ 2*M
    rw [Real.norm_eq_abs]
    exact bound p u.2 u.1 hp hpM
  · change ‖q*clip u.1-M*clip u.2‖ ≤ 2*M
    rw [Real.norm_eq_abs]
    exact bound q u.1 u.2 hq hqM

/-- Uniform Lipschitz constant 2M in the product sup metric. -/
theorem clippedFieldLipschitz (M : ℝ≥0) (p q : ℝ)
    (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpM : p ≤ (M : ℝ)) (hqM : q ≤ (M : ℝ)) :
    LipschitzWith (2*M) (field (M : ℝ) p q) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  have hM : 0 ≤ (M : ℝ) := M.property
  let D : ℝ := max |u.1-v.1| |u.2-v.2|
  have hD : 0 ≤ D := le_trans (abs_nonneg _) (le_max_left _ _)
  have h1 : |clip u.1-clip v.1| ≤ D := by
    have h := clipLipschitz.dist_le_mul u.1 v.1
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact le_trans h (le_max_left _ _)
  have h2 : |clip u.2-clip v.2| ≤ D := by
    have h := clipLipschitz.dist_le_mul u.2 v.2
    simp only [Real.dist_eq, NNReal.coe_one, one_mul] at h
    exact le_trans h (le_max_right _ _)
  have aux (a x y : ℝ) (ha : 0 ≤ a) (haM : a ≤ (M : ℝ))
      (hx : |x| ≤ D) (hy : |y| ≤ D) :
      |a*x-(M : ℝ)*y| ≤ 2*(M : ℝ)*D := by
    have ha' : a* |x| ≤ (M : ℝ)*D :=
      le_trans (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_right haM hD)
    have hm' := mul_le_mul_of_nonneg_left hy hM
    calc
      |a*x-(M : ℝ)*y| ≤ |a*x|+|(M : ℝ)*y| := by
        simpa using (abs_sub_le (a*x) 0 ((M : ℝ)*y))
      _ = a* |x|+(M : ℝ)* |y| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hM]
      _ ≤ 2*(M : ℝ)*D := by linarith
  simp only [Prod.dist_eq, Real.dist_eq, field, NNReal.coe_mul, NNReal.coe_ofNat]
  change max
    |(p*clip u.2-(M : ℝ)*clip u.1)-(p*clip v.2-(M : ℝ)*clip v.1)|
    |(q*clip u.1-(M : ℝ)*clip u.2)-(q*clip v.1-(M : ℝ)*clip v.2)|
    ≤ 2*(M : ℝ)*D
  apply max_le
  · rw [show (p*clip u.2-(M : ℝ)*clip u.1)-(p*clip v.2-(M : ℝ)*clip v.1) =
       p*(clip u.2-clip v.2)-(M : ℝ)*(clip u.1-clip v.1) by ring]
    exact aux p _ _ hp hpM h2 h1
  · rw [show (q*clip u.1-(M : ℝ)*clip u.2)-(q*clip v.1-(M : ℝ)*clip v.2) =
       q*(clip u.1-clip v.1)-(M : ℝ)*(clip u.2-clip v.2) by ring]
    exact aux q _ _ hq hqM h1 h2

/-- All normalized auxiliary solutions stay in the unit energy ball. -/
theorem energyBound
    (L M : ℝ) (p q x y : ℝ → ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 ≤ p t ∧ p t ≤ M)
    (hq : ∀ t ∈ Set.Icc 0 L, 0 ≤ q t ∧ q t ≤ M)
    (h0 : (x 0)^2+(y 0)^2 ≤ 1)
    (hx : ∀ t ∈ Set.Icc 0 L, HasDerivAt x (p t*clip (y t)-M*clip (x t)) t)
    (hy : ∀ t ∈ Set.Icc 0 L, HasDerivAt y (q t*clip (x t)-M*clip (y t)) t) :
    ∀ t ∈ Set.Icc 0 L, (x t)^2+(y t)^2 ≤ 1 := by
  let E : ℝ → ℝ := fun t => x t*x t+y t*y t
  let dE : ℝ → ℝ := fun t =>
    2*(x t*(p t*clip (y t)-M*clip (x t))+
      y t*(q t*clip (x t)-M*clip (y t)))
  have hd : ∀ t ∈ Set.Icc 0 L, HasDerivAt E (dE t) t := by
    intro t ht
    dsimp [E, dE]
    convert ((hx t ht).mul (hx t ht)).add ((hy t ht).mul (hy t ht)) using 1 <;> ring
  have hn : ∀ t ∈ Set.Icc 0 L, dE t ≤ 0 := by
    intro t ht
    have h := clippedDissipation M (p t) (q t) (x t) (y t)
      hM (hp t ht).1 (hq t ht).1 (hp t ht).2 (hq t ht).2
    dsimp [dE]
    linarith
  have hmono : AntitoneOn E (Set.Icc 0 L) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := dE) (convex_Icc 0 L)
    · intro t ht
      exact (hd t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hd t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact hn t (interior_subset ht)
  intro t ht
  have h0m : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL⟩
  have h := hmono h0m ht ht.1
  dsimp [E] at h
  nlinarith

/-- Each component of a vector of squared norm at most one is unclipped. -/
theorem clipOfEnergy (x y : ℝ) (h : x^2+y^2 ≤ 1) :
    clip x = x ∧ clip y = y := by
  have intervalOfSquare (a : ℝ) (ha : a^2 ≤ 1) : -1 ≤ a ∧ a ≤ 1 := by
    constructor
    · by_contra! hn
      have hpos := mul_pos (show 0 < -a-1 by linarith) (show 0 < -a+1 by linarith)
      nlinarith
    · by_contra! hn
      have hpos := mul_pos (show 0 < a-1 by linarith) (show 0 < a+1 by linarith)
      nlinarith
  obtain ⟨hxl, hxu⟩ := intervalOfSquare x (by nlinarith [sq_nonneg y])
  obtain ⟨hyl, hyu⟩ := intervalOfSquare y (by nlinarith [sq_nonneg x])
  exact ⟨clip_eq x hxl hxu, clip_eq y hyl hyu⟩

/-- Remove clipping and damping, yielding a solution of the original
    linear system on the same interval, with identical initial values. -/
theorem clippedToLinear
    (L M : ℝ) (p q x y : ℝ → ℝ) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hp : ∀ t ∈ Set.Icc 0 L, 0 ≤ p t ∧ p t ≤ M)
    (hq : ∀ t ∈ Set.Icc 0 L, 0 ≤ q t ∧ q t ≤ M)
    (h0 : (x 0)^2+(y 0)^2 ≤ 1)
    (hx : ∀ t ∈ Set.Icc 0 L, HasDerivAt x (p t*clip (y t)-M*clip (x t)) t)
    (hy : ∀ t ∈ Set.Icc 0 L, HasDerivAt y (q t*clip (x t)-M*clip (y t)) t) :
    ∃ Z Y : ℝ → ℝ, Z 0=x 0 ∧ Y 0=y 0 ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Z (p t*Y t) t) ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Y (q t*Z t) t) := by
  have hb := energyBound L M p q x y hL hM hp hq h0 hx hy
  let e : ℝ → ℝ := fun t => Real.exp (M*t)
  have he (t : ℝ) : HasDerivAt e (M*e t) t := by
    simpa [e, mul_comm] using ((hasDerivAt_id t).const_mul M).exp
  let Z : ℝ → ℝ := fun t => e t*x t
  let Y : ℝ → ℝ := fun t => e t*y t
  refine ⟨Z, Y, by simp [Z, e], by simp [Y, e], ?_, ?_⟩
  · intro t ht
    obtain ⟨hcX, hcY⟩ := clipOfEnergy (x t) (y t) (hb t ht)
    have hd := hx t ht
    rw [hcX, hcY] at hd
    dsimp [Z, Y]
    convert (he t).mul hd using 1 <;> ring
  · intro t ht
    obtain ⟨hcX, hcY⟩ := clipOfEnergy (x t) (y t) (hb t ht)
    have hd := hy t ht
    rw [hcX, hcY] at hd
    dsimp [Z, Y]
    convert (he t).mul hd using 1 <;> ring


/-- Apply the bounded Picard-Lindelöf theorem on [-1,L+1].
    This supplies full derivatives at both endpoints of [0,L]. -/
theorem boundedAuxiliaryExistence
    (L : ℝ) (M : ℝ≥0) (p q : ℝ → ℝ) (x0 y0 : ℝ)
    (hL : 0 ≤ L)
    (hpc : ContinuousOn p (Set.Icc (-1 : ℝ) (L+1)))
    (hqc : ContinuousOn q (Set.Icc (-1 : ℝ) (L+1)))
    (hp : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ p t ∧ p t ≤ (M : ℝ))
    (hq : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ q t ∧ q t ≤ (M : ℝ)) :
    ∃ x y : ℝ → ℝ, x 0=x0 ∧ y 0=y0 ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt x (p t*clip (y t)-(M : ℝ)*clip (x t)) t) ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt y (q t*clip (x t)-(M : ℝ)*clip (y t)) t) := by
  let t0 : Set.Icc (-1 : ℝ) (L+1) := ⟨0, ⟨by norm_num, by linarith⟩⟩
  let a : ℝ≥0 := ⟨2*(M : ℝ)*(L+1), by positivity⟩
  let f : ℝ → (ℝ × ℝ) → (ℝ × ℝ) :=
    fun t u => field (M : ℝ) (p t) (q t) u
  have hf : IsPicardLindelof f t0 (x0,y0) a 0 (2*M) (2*M) := by
    constructor
    · intro t ht
      exact (clippedFieldLipschitz M (p t) (q t)
        (hp t ht).1 (hq t ht).1 (hp t ht).2 (hq t ht).2).lipschitzOnWith
    · intro u hu
      have hleft : ContinuousOn
          (fun t => p t*clip u.2-(M : ℝ)*clip u.1)
          (Set.Icc (-1 : ℝ) (L+1)) :=
        (hpc.mul continuousOn_const).sub continuousOn_const
      have hright : ContinuousOn
          (fun t => q t*clip u.1-(M : ℝ)*clip u.2)
          (Set.Icc (-1 : ℝ) (L+1)) :=
        (hqc.mul continuousOn_const).sub continuousOn_const
      exact hleft.prodMk hright
    · intro t ht u hu
      simpa [f, NNReal.coe_mul] using clippedFieldBound (M : ℝ)
        (p t) (q t) u M.property (hp t ht).1 (hq t ht).1 (hp t ht).2 (hq t ht).2
    · change 2*(M : ℝ)*max ((L+1)-0) (0-(-1)) ≤ 2*(M : ℝ)*(L+1)-0
      simp only [sub_zero, zero_sub, neg_neg]
      rw [max_eq_left (by linarith : (1 : ℝ) ≤ L+1)]
  obtain ⟨alpha, ha0, had⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have ha0' : alpha 0 = (x0,y0) := ha0
  have hfull : ∀ t ∈ Set.Icc 0 L,
      HasDerivAt alpha (f t (alpha t)) t := by
    intro t ht
    have hlo : (-1 : ℝ) < t := by linarith [ht.1]
    have hhi : t < L+1 := by linarith [ht.2]
    exact (had t ⟨hlo.le,hhi.le⟩).hasDerivAt (Icc_mem_nhds hlo hhi)
  refine ⟨(fun t => (alpha t).1), (fun t => (alpha t).2),
      by simp [ha0'], by simp [ha0'], ?_, ?_⟩
  · intro t ht
    have h := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hfull t ht)
    simpa [f, field, Function.comp_def] using h
  · intro t ht
    have h := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hfull t ht)
    simpa [f, field, Function.comp_def] using h

/-- Full-period linear existence for any normalized initial point and
    continuous, nonnegative coefficients with a uniform bound on the
    slightly larger interval. -/
theorem linearExistence
    (L : ℝ) (M : ℝ≥0) (p q : ℝ → ℝ) (x0 y0 : ℝ)
    (hL : 0 ≤ L) (h0 : x0^2+y0^2 ≤ 1)
    (hpc : ContinuousOn p (Set.Icc (-1 : ℝ) (L+1)))
    (hqc : ContinuousOn q (Set.Icc (-1 : ℝ) (L+1)))
    (hp : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ p t ∧ p t ≤ (M : ℝ))
    (hq : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ q t ∧ q t ≤ (M : ℝ)) :
    ∃ Z Y : ℝ → ℝ, Z 0=x0 ∧ Y 0=y0 ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Z (p t*Y t) t) ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Y (q t*Z t) t) := by
  obtain ⟨x,y,hx0,hy0,hx,hy⟩ :=
    boundedAuxiliaryExistence L M p q x0 y0 hL hpc hqc hp hq
  have hsub : Set.Icc (0 : ℝ) L ⊆ Set.Icc (-1 : ℝ) (L+1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hinit : (x 0)^2+(y 0)^2 ≤ 1 := by
    rw [hx0,hy0]
    exact h0
  obtain ⟨Z,Y,hZ0,hY0,hZ,hY⟩ :=
    clippedToLinear L (M : ℝ) p q x y hL M.property
      (fun t ht => hp t (hsub ht)) (fun t ht => hq t (hsub ht)) hinit hx hy
  exact ⟨Z,Y,hZ0.trans hx0,hY0.trans hy0,hZ,hY⟩

/-- A full-period fundamental basis for arbitrary continuous nonnegative
    coefficients defined on the larger interval. Compactness supplies M. -/
theorem variableFundamentalBasis
    (L : ℝ) (p q : ℝ → ℝ) (hL : 0 ≤ L)
    (hpc : ContinuousOn p (Set.Icc (-1 : ℝ) (L+1)))
    (hqc : ContinuousOn q (Set.Icc (-1 : ℝ) (L+1)))
    (hp : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ p t)
    (hq : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ q t) :
    ∃ Z1 Y1 Z2 Y2 : ℝ → ℝ,
      Z1 0=1 ∧ Y1 0=0 ∧ Z2 0=0 ∧ Y2 0=1 ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Z1 (p t*Y1 t) t) ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Y1 (q t*Z1 t) t) ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Z2 (p t*Y2 t) t) ∧
      (∀ t ∈ Set.Icc 0 L, HasDerivAt Y2 (q t*Z2 t) t) := by
  have hne : (Set.Icc (-1 : ℝ) (L+1)).Nonempty :=
    ⟨0, ⟨by norm_num, by linarith⟩⟩
  obtain ⟨tp,htp,hmaxp⟩ := isCompact_Icc.exists_isMaxOn hne hpc
  obtain ⟨tq,htq,hmaxq⟩ := isCompact_Icc.exists_isMaxOn hne hqc
  let M : ℝ≥0 := ⟨max (p tp) (q tq), le_trans (hp tp htp) (le_max_left _ _)⟩
  have hp' : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ p t ∧ p t ≤ (M : ℝ) := by
    intro t ht
    exact ⟨hp t ht, le_trans (isMaxOn_iff.mp hmaxp t ht) (le_max_left _ _)⟩
  have hq' : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 ≤ q t ∧ q t ≤ (M : ℝ) := by
    intro t ht
    exact ⟨hq t ht, le_trans (isMaxOn_iff.mp hmaxq t ht) (le_max_right _ _)⟩
  obtain ⟨Z1,Y1,hZ1,hY1,h1,h2⟩ :=
    linearExistence L M p q 1 0 hL (by norm_num) hpc hqc hp' hq'
  obtain ⟨Z2,Y2,hZ2,hY2,h3,h4⟩ :=
    linearExistence L M p q 0 1 hL (by norm_num) hpc hqc hp' hq'
  exact ⟨Z1,Y1,Z2,Y2,hZ1,hY1,hZ2,hY2,h1,h2,h3,h4⟩

end CyclicDamping

#print axioms CyclicDamping.clipLipschitz
#print axioms CyclicDamping.clippedDissipation
#print axioms CyclicDamping.clippedFieldBound
#print axioms CyclicDamping.clippedFieldLipschitz
#print axioms CyclicDamping.energyBound
#print axioms CyclicDamping.clipOfEnergy
#print axioms CyclicDamping.clippedToLinear

#print axioms CyclicDamping.boundedAuxiliaryExistence
#print axioms CyclicDamping.linearExistence
#print axioms CyclicDamping.variableFundamentalBasis

open MeasureTheory

namespace CyclicFloquetFinal

theorem fullPeriodFloquet
    (L : ℝ) (w : ℝ → ℝ)
    (hL : 0 < L)
    (hwc : ContinuousOn w (Set.Icc (-1 : ℝ) (L+1)))
    (hw : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1), 0 < w t) :
    ∃ (lam : ℝ) (Z Y : ℝ → ℝ),
      1 < lam ∧
      CyclicMonodromy.Solves L w (fun t => 1+3/w t) Z Y ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Z t) ∧
      (∀ t ∈ Set.Icc 0 L, 0 < Y t) ∧
      Z L = lam*Z 0 ∧ Y L = lam*Y 0 ∧
      Real.exp (∫ t in (0 : ℝ)..L, Real.sqrt (w t+3)) ≤ lam ∧
      Real.exp (Real.sqrt 3*L) < lam := by
  have h1c : ContinuousOn (fun _ : ℝ => (1 : ℝ))
      (Set.Icc (-1 : ℝ) (L+1)) := continuousOn_const
  have h3c : ContinuousOn (fun _ : ℝ => (3 : ℝ))
      (Set.Icc (-1 : ℝ) (L+1)) := continuousOn_const
  have hqc : ContinuousOn (fun t => 1+3/w t)
      (Set.Icc (-1 : ℝ) (L+1)) :=
    h1c.add (h3c.div hwc (fun t ht => ne_of_gt (hw t ht)))
  have hqp : ∀ t ∈ Set.Icc (-1 : ℝ) (L+1),
      0 ≤ 1+3/w t := by
    intro t ht
    have hwt := hw t ht
    positivity
  obtain ⟨Z1, Y1, Z2, Y2, hz1, hy1, hz2, hy2,
      hZ1, hY1, hZ2, hY2⟩ :=
    CyclicDamping.variableFundamentalBasis
      L w (fun t => 1+3/w t) hL.le hwc hqc
      (fun t ht => (hw t ht).le) hqp
  have hsub : Set.Icc (0 : ℝ) L ⊆
      Set.Icc (-1 : ℝ) (L+1) := by
    intro t ht
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  exact CyclicFloquetAssembly.fundamentalFloquetBound
    L w Z1 Y1 Z2 Y2 hL (hwc.mono hsub)
    (fun t ht => hw t (hsub ht))
    ⟨hZ1, hY1⟩ ⟨hZ2, hY2⟩ hz1 hy1 hz2 hy2

end CyclicFloquetFinal

#print axioms CyclicFloquetFinal.fullPeriodFloquet