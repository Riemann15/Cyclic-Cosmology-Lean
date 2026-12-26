import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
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

/-! Stage 6C: harmonic reciprocal scale factor and its energy conditions.
    The definitions of rho and pressure are the Friedmann reductions
    for a spatially closed FLRW geometry in units 8*pi*G = 1.
    The geometric reduction itself is not formalized here.
-/
namespace CyclicHarmonicEnergy

noncomputable def profile (A B t : ℝ) : ℝ := A + B * Real.cos t
noncomputable def velocity (B t : ℝ) : ℝ := -B * Real.sin t
noncomputable def accel (B t : ℝ) : ℝ := -B * Real.cos t

noncomputable def density (A B t : ℝ) : ℝ :=
  3 * ((velocity B t)^2 + (profile A B t)^2)

noncomputable def pressure (A B t : ℝ) : ℝ :=
  2 * profile A B t * (accel B t + profile A B t) - density A B t

theorem profileDerivative (A B t : ℝ) :
    HasDerivAt (profile A B) (velocity B t) t := by
  unfold profile velocity
  convert (hasDerivAt_const t A).add ((Real.hasDerivAt_cos t).const_mul B) using 1 <;>
    (first | rfl | (funext x; rfl) | ring)

theorem velocityDerivative (B t : ℝ) :
    HasDerivAt (velocity B) (accel B t) t := by
  unfold velocity accel
  convert (Real.hasDerivAt_sin t).const_mul (-B) using 1 <;>
    (first | rfl | (funext x; rfl) | ring)

theorem profilePeriodic (A B : ℝ) :
    Function.Periodic (profile A B) (2 * Real.pi) := by
  intro t
  simp [profile, Real.cos_add_two_pi]

theorem profileBounds (A B : ℝ) (hB : 0 ≤ B) (t : ℝ) :
    A - B ≤ profile A B t ∧ profile A B t ≤ A + B := by
  have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) hB
  have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one t) hB
  unfold profile
  exact ⟨by linarith, by linarith⟩

theorem profileExtrema (A B : ℝ) :
    profile A B 0 = A + B ∧ profile A B Real.pi = A - B := by
  constructor
  · simp [profile]
  · simp [profile, sub_eq_add_neg] <;> ring

theorem profileNonconstant (A B : ℝ) (hB : 0 < B) :
    profile A B 0 ≠ profile A B Real.pi := by
  rw [(profileExtrema A B).1, (profileExtrema A B).2]
  intro h
  linarith

theorem nullEnergyIdentity (A B t : ℝ) :
    density A B t + pressure A B t = 2 * A * profile A B t := by
  simp only [pressure, density, profile, accel]
  ring

theorem nullEnergyStrict (A B : ℝ) (hB : 0 < B) (hAB : B < A)
    (t : ℝ) : 0 < density A B t + pressure A B t := by
  have hA : 0 < A := lt_trans hB hAB
  have hp : 0 < profile A B t :=
    lt_of_lt_of_le (sub_pos.mpr hAB) (profileBounds A B hB.le t).1
  rw [nullEnergyIdentity]
  exact mul_pos (by linarith) hp

theorem dominantEnergyIdentity (A B t : ℝ) :
    density A B t - pressure A B t =
      4 * A^2 + 6 * B^2 + 10 * A * B * Real.cos t := by
  calc
    density A B t - pressure A B t =
        4 * A^2 + 6 * B^2 * (Real.sin t ^ 2 + Real.cos t ^ 2) +
          10 * A * B * Real.cos t := by
      simp only [density, pressure, velocity, profile, accel]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq] <;> ring

theorem dominantEnergyLowerBound (A B : ℝ) (hB : 0 < B) (hAB : B < A)
    (t : ℝ) :
    2 * (A - B) * (2 * A - 3 * B) ≤ density A B t - pressure A B t := by
  have hA : 0 < A := lt_trans hB hAB
  have hcoef : 0 ≤ 10 * A * B :=
    mul_nonneg (mul_nonneg (by norm_num) hA.le) hB.le
  have hpos := mul_nonneg hcoef (show 0 ≤ 1 + Real.cos t by
    linarith [Real.neg_one_le_cos t])
  rw [dominantEnergyIdentity]
  nlinarith only [hpos]

/-- Exact DEC criterion for the positive harmonic profile, with DEC expressed
    as the pair rho+p >= 0 and rho-p >= 0. -/
theorem dominantEnergyIff (A B : ℝ) (hB : 0 < B) (hAB : B < A) :
    (∀ t : ℝ, 0 ≤ density A B t + pressure A B t ∧
      0 ≤ density A B t - pressure A B t) ↔ 3 * B ≤ 2 * A := by
  constructor
  · intro h
    have he := (h Real.pi).2
    rw [dominantEnergyIdentity, Real.cos_pi] at he
    have hfact : 0 ≤ 2 * (A - B) * (2 * A - 3 * B) := by
      nlinarith only [he]
    by_contra! hn
    have hneg := mul_neg_of_pos_of_neg
      (show 0 < 2 * (A - B) by linarith)
      (show 2 * A - 3 * B < 0 by linarith)
    exact (not_lt_of_ge hfact) hneg
  · intro h t
    refine ⟨(nullEnergyStrict A B hB hAB t).le, ?_⟩
    have hprod : 0 ≤ 2 * (A - B) * (2 * A - 3 * B) :=
      mul_nonneg (by linarith) (by linarith)
    exact le_trans hprod (dominantEnergyLowerBound A B hB hAB t)

/-- The maximum/minimum scale-factor ratio is at most five precisely when
    the harmonic profile satisfies the dominant energy criterion. -/
theorem dominantContrastIff (A B : ℝ) (hAB : B < A) :
    (A + B) / (A - B) ≤ 5 ↔ 3 * B ≤ 2 * A := by
  rw [div_le_iff₀ (sub_pos.mpr hAB)]
  constructor <;> intro h <;> linarith

theorem strongEnergyIdentity (A B t : ℝ) :
    density A B t + 3 * pressure A B t =
      -6 * B * (B + A * Real.cos t) := by
  calc
    density A B t + 3 * pressure A B t =
        -6 * A * B * Real.cos t -
          6 * B^2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by
      simp only [density, pressure, velocity, profile, accel]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq] <;> ring

theorem strongEnergyFailure (A B : ℝ) (hB : 0 < B) (hAB : B < A) :
    density A B 0 + 3 * pressure A B 0 < 0 := by
  rw [strongEnergyIdentity, Real.cos_zero, mul_one]
  have hsum : 0 < B + A := by linarith
  exact mul_neg_of_neg_of_pos (by nlinarith) hsum

/-- All three integrated clock parameters are global for the same nonconstant
    harmonic family, independent of the DEC threshold. -/
theorem harmonicClocks (A B : ℝ) (hB : 0 < B) (hAB : B < A) :
    Function.Bijective (CyclicGeodesicClock.clock
      (CyclicGeodesicClock.cosmicRate (profile A B))) ∧
    (∀ P : ℝ, 0 < P → Function.Bijective (CyclicGeodesicClock.clock
      (CyclicGeodesicClock.nullRate (profile A B) P))) ∧
    (∀ P : ℝ, Function.Bijective (CyclicGeodesicClock.clock
      (CyclicGeodesicClock.timelikeRate (profile A B) P))) := by
  have hcont : Continuous (profile A B) := by
    unfold profile
    exact continuous_const.add (continuous_const.mul Real.continuous_cos)
  have hm : 0 < A - B := sub_pos.mpr hAB
  have hb : ∀ t : ℝ, A - B ≤ profile A B t ∧ profile A B t ≤ A + B :=
    profileBounds A B hB.le
  refine ⟨CyclicGeodesicClock.cosmicClockBijective (profile A B)
    (A - B) (A + B) hm hcont hb, ?_, ?_⟩
  · intro P hP
    exact CyclicGeodesicClock.nullClockBijective (profile A B)
      (A - B) (A + B) P hm hP hcont hb
  · intro P
    exact CyclicGeodesicClock.timelikeClockBijective (profile A B)
      (A - B) (A + B) P hm hcont hb

end CyclicHarmonicEnergy

#print axioms CyclicHarmonicEnergy.profileDerivative
#print axioms CyclicHarmonicEnergy.velocityDerivative
#print axioms CyclicHarmonicEnergy.profilePeriodic
#print axioms CyclicHarmonicEnergy.profileBounds
#print axioms CyclicHarmonicEnergy.profileExtrema
#print axioms CyclicHarmonicEnergy.profileNonconstant
#print axioms CyclicHarmonicEnergy.nullEnergyIdentity
#print axioms CyclicHarmonicEnergy.nullEnergyStrict
#print axioms CyclicHarmonicEnergy.dominantEnergyIdentity
#print axioms CyclicHarmonicEnergy.dominantEnergyLowerBound
#print axioms CyclicHarmonicEnergy.dominantEnergyIff
#print axioms CyclicHarmonicEnergy.dominantContrastIff
#print axioms CyclicHarmonicEnergy.strongEnergyIdentity
#print axioms CyclicHarmonicEnergy.strongEnergyFailure
#print axioms CyclicHarmonicEnergy.harmonicClocks

/-! Stage 6D. Reduced null expansions, curvature bounds, and compactness
    of the unit spatial spheres. For the metric
    g = a(eta)^2 (-d eta^2 + d chi^2 + sin(chi)^2 d Omega_2^2),
    the two future null normals normalized by a comoving observer give
    theta_± = -2u' ± 2u cos(chi)/sin(chi).
    The formulas for the Lorentzian metric and curvature are mathematical
    modeling inputs, not a mechanized derivation of the connection.
-/
namespace CyclicPenroseScope
open CyclicHarmonicEnergy

noncomputable def expansionPlus (u v chi : ℝ) : ℝ :=
  -2 * v + 2 * u * (Real.cos chi / Real.sin chi)

noncomputable def expansionMinus (u v chi : ℝ) : ℝ :=
  -2 * v - 2 * u * (Real.cos chi / Real.sin chi)

theorem equatorExpansion (u v : ℝ) :
    expansionPlus u v (Real.pi / 2) = -2 * v ∧
    expansionMinus u v (Real.pi / 2) = -2 * v := by
  simp [expansionPlus, expansionMinus, Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- A contracting equatorial 2-sphere has both future expansions negative. -/
theorem harmonicTrappedEquator (A B : ℝ) (hB : 0 < B) :
    expansionPlus (profile A B (-(Real.pi / 2)))
      (velocity B (-(Real.pi / 2))) (Real.pi / 2) < 0 ∧
    expansionMinus (profile A B (-(Real.pi / 2)))
      (velocity B (-(Real.pi / 2))) (Real.pi / 2) < 0 := by
  have hv : velocity B (-(Real.pi / 2)) = B := by
    simp [velocity, Real.sin_neg, Real.sin_pi_div_two]
  have he := equatorExpansion (profile A B (-(Real.pi / 2)))
    (velocity B (-(Real.pi / 2)))
  constructor
  · rw [he.1, hv]
    linarith
  · rw [he.2, hv]
    linarith

/-- In the expanding half cycle the same equatorial 2-sphere is anti-trapped. -/
theorem harmonicAntiTrappedEquator (A B : ℝ) (hB : 0 < B) :
    0 < expansionPlus (profile A B (Real.pi / 2))
      (velocity B (Real.pi / 2)) (Real.pi / 2) ∧
    0 < expansionMinus (profile A B (Real.pi / 2))
      (velocity B (Real.pi / 2)) (Real.pi / 2) := by
  have hv : velocity B (Real.pi / 2) = -B := by
    simp [velocity, Real.sin_pi_div_two]
  have he := equatorExpansion (profile A B (Real.pi / 2))
    (velocity B (Real.pi / 2))
  constructor
  · rw [he.1, hv]
    linarith
  · rw [he.2, hv]
    linarith

/-- A trapped equator can coexist with strict NEC and DEC in this model. -/
theorem trappedEnergyWitness (A B : ℝ) (hB : 0 < B) (hAB : B < A)
    (hDEC : 3 * B ≤ 2 * A) :
    ∃ t : ℝ, 0 < density A B t + pressure A B t ∧
      0 ≤ density A B t - pressure A B t ∧
      expansionPlus (profile A B t) (velocity B t) (Real.pi / 2) < 0 ∧
      expansionMinus (profile A B t) (velocity B t) (Real.pi / 2) < 0 := by
  let t := -(Real.pi / 2)
  have hdec := (dominantEnergyIff A B hB hAB).2 hDEC
  have htrap := harmonicTrappedEquator A B hB
  exact ⟨t, nullEnergyStrict A B hB hAB t, (hdec t).2, htrap.1, htrap.2⟩

/-- The orthonormal FLRW temporal and spatial curvature coefficients:
    q = a_ddot/a ; s = H^2 + 1/a^2. -/
noncomputable def temporalCurvature (A B t : ℝ) : ℝ :=
  (velocity B t)^2 - profile A B t * accel B t

noncomputable def spatialCurvature (A B t : ℝ) : ℝ :=
  (velocity B t)^2 + (profile A B t)^2

/-- The reduced FLRW Kretschmann scalar, R_abcd R^abcd. -/
noncomputable def kretschmann (A B t : ℝ) : ℝ :=
  12 * ((temporalCurvature A B t)^2 + (spatialCurvature A B t)^2)

theorem temporalCurvatureIdentity (A B t : ℝ) :
    temporalCurvature A B t = B^2 + A * B * Real.cos t := by
  calc
    temporalCurvature A B t =
        B^2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + A * B * Real.cos t := by
      simp only [temporalCurvature, velocity, profile, accel]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq] <;> ring

theorem spatialCurvatureIdentity (A B t : ℝ) :
    spatialCurvature A B t = A^2 + B^2 + 2 * A * B * Real.cos t := by
  calc
    spatialCurvature A B t =
        A^2 + B^2 * (Real.sin t ^ 2 + Real.cos t ^ 2) + 2 * A * B * Real.cos t := by
      simp only [spatialCurvature, velocity, profile]
      ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq] <;> ring

theorem temporalCurvatureBounds (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (t : ℝ) :
    -(B * (A + B)) ≤ temporalCurvature A B t ∧
      temporalCurvature A B t ≤ B * (A + B) := by
  have hlo := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos t) (mul_nonneg hA hB)
  have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one t) (mul_nonneg hA hB)
  rw [temporalCurvatureIdentity]
  exact ⟨by nlinarith only [hlo, sq_nonneg B], by nlinarith only [hhi]⟩

theorem spatialCurvatureBounds (A B : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (t : ℝ) :
    0 ≤ spatialCurvature A B t ∧ spatialCurvature A B t ≤ (A + B)^2 := by
  constructor
  · exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · have hhi := mul_le_mul_of_nonneg_left (Real.cos_le_one t) (mul_nonneg hA hB)
    rw [spatialCurvatureIdentity]
    nlinarith only [hhi]

theorem kretschmannBound (A B : ℝ) (hB : 0 < B) (hAB : B < A) (t : ℝ) :
    0 ≤ kretschmann A B t ∧
    kretschmann A B t ≤ 12 * ((B * (A + B))^2 + ((A + B)^2)^2) := by
  have hA : 0 < A := lt_trans hB hAB
  have hq := temporalCurvatureBounds A B hA.le hB.le t
  have hs := spatialCurvatureBounds A B hA.le hB.le t
  have hq1 : 0 ≤ B * (A + B) - temporalCurvature A B t :=
    sub_nonneg.mpr hq.2
  have hq2 : 0 ≤ B * (A + B) + temporalCurvature A B t := by
    linarith only [hq.1]
  have hqsq : (temporalCurvature A B t)^2 ≤ (B * (A + B))^2 := by
    nlinarith only [mul_nonneg hq1 hq2]
  have hssq : (spatialCurvature A B t)^2 ≤ ((A + B)^2)^2 := by
    simpa only [pow_two] using
      mul_le_mul hs.2 hs.2 hs.1 (sq_nonneg (A + B))
  unfold kretschmann
  exact ⟨mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _)),
    by linarith only [hqsq, hssq]⟩

/-- Compactness of the actual Euclidean unit sphere, not of a declared
    abstract dummy object. n=4 is S^3 and n=3 is S^2. -/
theorem sphereCompact (n : ℕ) :
    IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  isCompact_sphere _ _

theorem spatialSliceCompact :
    IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  sphereCompact 4

theorem equatorSphereCompact :
    IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  sphereCompact 3

/-- A concrete nonvacuous instance, using A=2, B=1. -/
theorem explicitTrappedWitness :
    ∃ t : ℝ, 0 < density 2 1 t + pressure 2 1 t ∧
      0 ≤ density 2 1 t - pressure 2 1 t ∧
      expansionPlus (profile 2 1 t) (velocity 1 t) (Real.pi / 2) < 0 ∧
      expansionMinus (profile 2 1 t) (velocity 1 t) (Real.pi / 2) < 0 :=
  trappedEnergyWitness 2 1 (by norm_num) (by norm_num) (by norm_num)

end CyclicPenroseScope

#print axioms CyclicPenroseScope.equatorExpansion
#print axioms CyclicPenroseScope.harmonicTrappedEquator
#print axioms CyclicPenroseScope.harmonicAntiTrappedEquator
#print axioms CyclicPenroseScope.trappedEnergyWitness
#print axioms CyclicPenroseScope.temporalCurvatureIdentity
#print axioms CyclicPenroseScope.spatialCurvatureIdentity
#print axioms CyclicPenroseScope.temporalCurvatureBounds
#print axioms CyclicPenroseScope.spatialCurvatureBounds
#print axioms CyclicPenroseScope.kretschmannBound
#print axioms CyclicPenroseScope.sphereCompact
#print axioms CyclicPenroseScope.spatialSliceCompact
#print axioms CyclicPenroseScope.equatorSphereCompact
#print axioms CyclicPenroseScope.explicitTrappedWitness
