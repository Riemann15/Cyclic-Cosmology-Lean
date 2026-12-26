import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith

/-!
Stage 6B: global clock parametrization for the closed FLRW model.
Conformal time eta ranges over R; u = 1/a, 0 < m <= u <= M.
The scalar clock rates are the usual first integrals of FLRW geometry.
The Lorentzian metric, its connection and the geodesic equations themselves
are not formalized in this file.
-/
namespace CyclicGeodesicClock

noncomputable def clock (rate : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in 0..t, rate x

theorem clockDerivative (rate : ℝ → ℝ) (hr : Continuous rate) (t : ℝ) :
    HasDerivAt (clock rate) (rate t) t := by
  exact (hr.integral_hasStrictDerivAt 0 t).hasDerivAt

/-- A uniform lower derivative bound gives a global growth estimate. -/
theorem clockGap (f r : ℝ → ℝ) (c : ℝ)
    (hd : ∀ t : ℝ, HasDerivAt f (r t) t)
    (hr : ∀ t : ℝ, c ≤ r t) (s t : ℝ) (hst : s ≤ t) :
    c * (t - s) ≤ f t - f s := by
  rcases eq_or_lt_of_le hst with h | h
  · subst t
    simp
  · have hc : Continuous f :=
      continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
    obtain ⟨x, _, he⟩ := exists_hasDerivAt_eq_slope f r h
      hc.continuousOn (fun x _ => hd x)
    have hb : c ≤ (f t - f s) / (t - s) := by rw [← he]; exact hr x
    exact (le_div_iff₀ (sub_pos.mpr h)).mp hb

/-- A differentiable real clock with uniformly positive rate is a bijection
    onto the entire real line: no finite endpoint in either direction. -/
theorem clockBijective (f r : ℝ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd : ∀ t : ℝ, HasDerivAt f (r t) t)
    (hr : ∀ t : ℝ, c ≤ r t) : Function.Bijective f := by
  have hmono : StrictMono f := by
    intro s t hst
    have hg := clockGap f r c hd hr s t hst.le
    have hp := mul_pos hc (sub_pos.mpr hst)
    linarith
  refine ⟨hmono.injective, ?_⟩
  intro y
  let R : ℝ := (|y - f 0| + 1) / c
  have hR : 0 < R := div_pos (by linarith [abs_nonneg (y - f 0)]) hc
  have hmul : c * R = |y - f 0| + 1 := by
    dsimp [R]
    rw [mul_comm c, div_mul_cancel₀ _ (ne_of_gt hc)]
  have hleft := clockGap f r c hd hr (-R) 0 (by linarith)
  have hright := clockGap f r c hd hr 0 R hR.le
  have hy : y ∈ Set.Icc (f (-R)) (f R) := by
    constructor
    · linarith [neg_abs_le (y - f 0)]
    · linarith [le_abs_self (y - f 0)]
  have hcont : Continuous f :=
    continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc
    (show -R ≤ R by linarith) hcont.continuousOn hy
  exact ⟨t, ht⟩

theorem integratedClockBijective (r : ℝ → ℝ) (c : ℝ)
    (hc : 0 < c) (hcont : Continuous r)
    (hr : ∀ t : ℝ, c ≤ r t) : Function.Bijective (clock r) :=
  clockBijective (clock r) r c hc (clockDerivative r hcont) hr

noncomputable def cosmicRate (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 / u t

noncomputable def nullRate (u : ℝ → ℝ) (P t : ℝ) : ℝ :=
  1 / (P * (u t)^2)

noncomputable def timelikeRate (u : ℝ → ℝ) (P t : ℝ) : ℝ :=
  1 / (u t * Real.sqrt (1 + P^2 * (u t)^2))

/-- Cosmic time is a global parameter. -/
theorem cosmicClockBijective (u : ℝ → ℝ) (m M : ℝ)
    (hm : 0 < m) (hu : Continuous u)
    (hb : ∀ t : ℝ, m ≤ u t ∧ u t ≤ M) :
    Function.Bijective (clock (cosmicRate u)) := by
  have hp (t : ℝ) : 0 < u t := lt_of_lt_of_le hm (hb t).1
  have hM : 0 < M := lt_of_lt_of_le (hp 0) (hb 0).2
  apply integratedClockBijective _ (1 / M) (one_div_pos.mpr hM)
  · unfold cosmicRate
    exact continuous_const.div hu (fun t => ne_of_gt (hp t))
  · intro t
    exact one_div_le_one_div_of_le (hp t) (hb t).2

/-- The null affine clock has unbounded range in both directions.
    P is the strictly positive conserved spatial momentum magnitude. -/
theorem nullClockBijective (u : ℝ → ℝ) (m M P : ℝ)
    (hm : 0 < m) (hP : 0 < P) (hu : Continuous u)
    (hb : ∀ t : ℝ, m ≤ u t ∧ u t ≤ M) :
    Function.Bijective (clock (nullRate u P)) := by
  have hp (t : ℝ) : 0 < u t := lt_of_lt_of_le hm (hb t).1
  have hM : 0 < M := lt_of_lt_of_le (hp 0) (hb 0).2
  have hdpos (t : ℝ) : 0 < P * (u t)^2 := mul_pos hP (pow_pos (hp t) 2)
  apply integratedClockBijective _ (1 / (P * M^2))
    (one_div_pos.mpr (mul_pos hP (pow_pos hM 2)))
  · unfold nullRate
    have hd : Continuous (fun t : ℝ => P * (u t)^2) :=
      continuous_const.mul (hu.pow 2)
    exact continuous_const.div hd (fun t => ne_of_gt (hdpos t))
  · intro t
    have hs : (u t)^2 ≤ M^2 := by
      simpa only [pow_two] using
        mul_le_mul (hb t).2 (hb t).2 (hp t).le hM.le
    exact one_div_le_one_div_of_le (hdpos t) (mul_le_mul_of_nonneg_left hs hP.le)

/-- Timelike proper time has unbounded range in both directions,
    including the comoving case P = 0. -/
theorem timelikeClockBijective (u : ℝ → ℝ) (m M P : ℝ)
    (hm : 0 < m) (hu : Continuous u)
    (hb : ∀ t : ℝ, m ≤ u t ∧ u t ≤ M) :
    Function.Bijective (clock (timelikeRate u P)) := by
  have hp (t : ℝ) : 0 < u t := lt_of_lt_of_le hm (hb t).1
  have hM : 0 < M := lt_of_lt_of_le (hp 0) (hb 0).2
  have hsqrt (x : ℝ) : 0 < Real.sqrt (1 + P^2 * x^2) :=
    Real.sqrt_pos.mpr (by linarith [mul_nonneg (sq_nonneg P) (sq_nonneg x)])
  have hdpos (t : ℝ) : 0 < u t * Real.sqrt (1 + P^2 * (u t)^2) :=
    mul_pos (hp t) (hsqrt (u t))
  apply integratedClockBijective _ (1 / (M * Real.sqrt (1 + P^2 * M^2)))
    (one_div_pos.mpr (mul_pos hM (hsqrt M)))
  · unfold timelikeRate
    have hi : Continuous (fun t : ℝ => 1 + P^2 * (u t)^2) :=
      continuous_const.add (continuous_const.mul (hu.pow 2))
    have hs : Continuous (fun t : ℝ => Real.sqrt (1 + P^2 * (u t)^2)) :=
      Real.continuous_sqrt.comp hi
    exact continuous_const.div (hu.mul hs) (fun t => ne_of_gt (hdpos t))
  · intro t
    have hs : (u t)^2 ≤ M^2 := by
      simpa only [pow_two] using
        mul_le_mul (hb t).2 (hb t).2 (hp t).le hM.le
    have hi : 1 + P^2 * (u t)^2 ≤ 1 + P^2 * M^2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs (sq_nonneg P)) 1
    have hr := Real.sqrt_le_sqrt hi
    exact one_div_le_one_div_of_le (hdpos t)
      (mul_le_mul (hb t).2 hr (Real.sqrt_nonneg _) hM.le)

end CyclicGeodesicClock

#print axioms CyclicGeodesicClock.clockDerivative
#print axioms CyclicGeodesicClock.clockGap
#print axioms CyclicGeodesicClock.clockBijective
#print axioms CyclicGeodesicClock.integratedClockBijective
#print axioms CyclicGeodesicClock.cosmicClockBijective
#print axioms CyclicGeodesicClock.nullClockBijective
#print axioms CyclicGeodesicClock.timelikeClockBijective
