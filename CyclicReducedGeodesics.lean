import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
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

/-!
Stage 6E. Globally parametrized solutions of the actual two-coordinate
reduced causal geodesic ODE along a great circle of S^3.
g = u(eta)^(-2) (-d eta^2 + d chi^2), chi is the real lift of
the angular coordinate along a great circle (not a polar coordinate).
The two geodesic equations are
eta'' = (u'/u)(eta'^2+chi'^2), chi'' = 2(u'/u) eta' chi'.
Here primes on eta,chi are affine-parameter derivatives, while u'
is the conformal-time derivative. Christoffel reduction from the
full Lorentzian manifold remains an external geometric bridge.
-/
namespace CyclicReducedGeodesics
open CyclicGeodesicClock

noncomputable def etaSpeed (u : ℝ → ℝ) (eps P t : ℝ) : ℝ :=
  u t * Real.sqrt (eps + P^2 * (u t)^2)

noncomputable def chiSpeed (u : ℝ → ℝ) (P t : ℝ) : ℝ :=
  P * (u t)^2

noncomputable def etaSlope (u v : ℝ → ℝ) (eps P t : ℝ) : ℝ :=
  v t * Real.sqrt (eps + P^2 * (u t)^2) +
    u t * (2 * P^2 * u t * v t / (2 * Real.sqrt (eps + P^2 * (u t)^2)))

noncomputable def chiSlope (u v : ℝ → ℝ) (P t : ℝ) : ℝ :=
  2 * P * u t * v t

/-- Construct the differentiable inverse of a real clock.
    The proof uses the verified lower growth bound, surjectivity,
    and the local inverse derivative theorem. -/
theorem inverseClockExists (V : ℝ → ℝ) (C : ℝ) (hC : 0 < C)
    (hcont : Continuous V) (hV : ∀ t : ℝ, 0 < V t ∧ V t ≤ C) :
    ∃ eta : ℝ → ℝ, Function.Bijective eta ∧
      (∀ s : ℝ, HasDerivAt eta (V (eta s)) s) := by
  let r : ℝ → ℝ := fun t => 1 / V t
  have hrcont : Continuous r := by
    exact continuous_const.div hcont (fun t => ne_of_gt (hV t).1)
  have hr (t : ℝ) : 1 / C ≤ r t :=
    one_div_le_one_div_of_le (hV t).1 (hV t).2
  have hbij := integratedClockBijective r (1 / C)
    (one_div_pos.mpr hC) hrcont hr
  have hm : StrictMono (clock r) := by
    intro a b hab
    have hg := clockGap (clock r) r (1 / C)
      (clockDerivative r hrcont) hr a b hab.le
    have hp := mul_pos (one_div_pos.mpr hC) (sub_pos.mpr hab)
    linarith
  let eta : ℝ → ℝ := fun s => Classical.choose (hbij.2 s)
  have hright (s : ℝ) : clock r (eta s) = s :=
    Classical.choose_spec (hbij.2 s)
  have hleft (t : ℝ) : eta (clock r t) = t :=
    hbij.1 (hright (clock r t))
  have hsurj : Function.Surjective eta := fun t => ⟨clock r t, hleft t⟩
  have hinj : Function.Injective eta := by
    intro a b hab
    calc
      a = clock r (eta a) := (hright a).symm
      _ = clock r (eta b) := congrArg (clock r) hab
      _ = b := hright b
  have hmon : Monotone eta := by
    intro a b hab
    by_contra! h
    have hlt := hm h
    rw [hright b, hright a] at hlt
    exact (not_lt_of_ge hab) hlt
  have hcontEta : Continuous eta := hmon.continuous_of_surjective hsurj
  refine ⟨eta, ⟨hinj, hsurj⟩, ?_⟩
  intro s
  have hn : r (eta s) ≠ 0 := ne_of_gt (one_div_pos.mpr (hV (eta s)).1)
  have h := HasDerivAt.of_local_left_inverse
    (hcontEta.continuousAt : ContinuousAt eta s)
    (clockDerivative r hrcont (eta s)) hn (Filter.Eventually.of_forall hright)
  simpa only [r, one_div, inv_inv] using h

theorem speedNormalization (u : ℝ → ℝ) (eps P t : ℝ)
    (hD : 0 ≤ eps + P^2 * (u t)^2) :
    (etaSpeed u eps P t)^2 - (chiSpeed u P t)^2 = eps * (u t)^2 := by
  unfold etaSpeed chiSpeed
  rw [mul_pow, Real.sq_sqrt hD]
  ring

theorem momentumIdentity (u : ℝ → ℝ) (P t : ℝ) (hp : 0 < u t) :
    chiSpeed u P t / (u t)^2 = P := by
  unfold chiSpeed
  field_simp [ne_of_gt hp] <;> ring

theorem etaSpeedDerivative (u v : ℝ → ℝ) (eps P t : ℝ)
    (hu : HasDerivAt u (v t) t) (hD : 0 < eps + P^2 * (u t)^2) :
    HasDerivAt (etaSpeed u eps P) (etaSlope u v eps P t) t := by
  have hDderiv : HasDerivAt (fun x : ℝ => eps + P^2 * (u x)^2)
      (2 * P^2 * u t * v t) t := by
    convert (hasDerivAt_const t eps).add ((hu.fun_pow 2).const_mul (P^2)) using 1 <;>
      (first | rfl | (funext x; rfl) | (norm_num <;> ring))
  have hs := hDderiv.sqrt (ne_of_gt hD)
  unfold etaSpeed etaSlope
  exact hu.mul hs

theorem chiSpeedDerivative (u v : ℝ → ℝ) (P t : ℝ)
    (hu : HasDerivAt u (v t) t) :
    HasDerivAt (chiSpeed u P) (chiSlope u v P t) t := by
  unfold chiSpeed chiSlope
  convert (hu.fun_pow 2).const_mul P using 1 <;>
    (first | rfl | (funext x; rfl) | (norm_num <;> ring))

/-- These identities turn the chain rule into the reduced geodesic equations. -/
theorem accelerationAlgebra (x y z P : ℝ) (hx : 0 < x) (hz : 0 < z) :
    (y * z + x * (2 * P^2 * x * y / (2 * z))) * (x * z) =
      (y / x) * ((x * z)^2 + (P * x^2)^2) ∧
    (2 * P * x * y) * (x * z) =
      2 * (y / x) * (x * z) * (P * x^2) := by
  constructor
  · field_simp [ne_of_gt hx, ne_of_gt hz] <;> ring
  · field_simp [ne_of_gt hx] <;> ring

/-- Explicit derivative equations, not an assumed 'completeness' predicate.
    eta and chi are defined on all of R, and eta covers every conformal phase. -/
def ReducedSolution (u v : ℝ → ℝ) (eps P : ℝ) (eta chi : ℝ → ℝ) : Prop :=
  Function.Bijective eta ∧ ∀ s : ℝ,
    let t := eta s
    let E := etaSpeed u eps P t
    let Q := chiSpeed u P t
    0 < E ∧
    HasDerivAt eta E s ∧
    HasDerivAt chi Q s ∧
    HasDerivAt (fun x => etaSpeed u eps P (eta x))
      ((v t / u t) * (E^2 + Q^2)) s ∧
    HasDerivAt (fun x => chiSpeed u P (eta x))
      (2 * (v t / u t) * E * Q) s ∧
    E^2 - Q^2 = eps * (u t)^2 ∧
    Q / (u t)^2 = P

/-- General global solution with the prescribed momentum and normalization.
    The strict lower radicand condition includes eps=0, P>0 and eps=1,
    arbitrary P. -/
theorem globalReducedGeodesic (u v : ℝ → ℝ) (m M eps P : ℝ)
    (hm : 0 < m) (hu : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hb : ∀ t : ℝ, m ≤ u t ∧ u t ≤ M)
    (hD : 0 < eps + P^2 * m^2) :
    ∃ eta chi : ℝ → ℝ, ReducedSolution u v eps P eta chi := by
  have hp (t : ℝ) : 0 < u t := lt_of_lt_of_le hm (hb t).1
  have hM : 0 < M := lt_of_lt_of_le (hp 0) (hb 0).2
  have hslo (t : ℝ) : m^2 ≤ (u t)^2 := by
    simpa only [pow_two] using mul_le_mul (hb t).1 (hb t).1 hm.le (hp t).le
  have hshi (t : ℝ) : (u t)^2 ≤ M^2 := by
    simpa only [pow_two] using mul_le_mul (hb t).2 (hb t).2 (hp t).le hM.le
  have hpos (t : ℝ) : 0 < eps + P^2 * (u t)^2 := by
    have h := mul_le_mul_of_nonneg_left (hslo t) (sq_nonneg P)
    linarith
  have hupper (t : ℝ) : eps + P^2 * (u t)^2 ≤ eps + P^2 * M^2 := by
    have h := mul_le_mul_of_nonneg_left (hshi t) (sq_nonneg P)
    linarith
  let V := etaSpeed u eps P
  let W := chiSpeed u P
  let C := M * Real.sqrt (eps + P^2 * M^2)
  have hC : 0 < C := mul_pos hM
    (Real.sqrt_pos.mpr (lt_of_lt_of_le (hpos 0) (hupper 0)))
  have hVpos (t : ℝ) : 0 < V t := mul_pos (hp t) (Real.sqrt_pos.mpr (hpos t))
  have hVupper (t : ℝ) : V t ≤ C :=
    mul_le_mul (hb t).2 (Real.sqrt_le_sqrt (hupper t))
      (Real.sqrt_nonneg _) hM.le
  have huc : Continuous u :=
    continuous_iff_continuousAt.mpr (fun t => (hu t).continuousAt)
  have hrad : Continuous (fun t : ℝ => eps + P^2 * (u t)^2) :=
    continuous_const.add (continuous_const.mul (huc.pow 2))
  have hVc : Continuous V := huc.mul (Real.continuous_sqrt.comp hrad)
  have hWc : Continuous W := continuous_const.mul (huc.pow 2)
  obtain ⟨eta, hEtaBij, hEta⟩ := inverseClockExists V C hC hVc
    (fun t => ⟨hVpos t, hVupper t⟩)
  let rChi : ℝ → ℝ := fun t => W t / V t
  have hChiCont : Continuous rChi := hWc.div hVc (fun t => ne_of_gt (hVpos t))
  let chi : ℝ → ℝ := (clock rChi) ∘ eta
  refine ⟨eta, chi, ?_⟩
  unfold ReducedSolution
  refine ⟨hEtaBij, ?_⟩
  intro s
  dsimp
  have hChiDeriv : HasDerivAt chi (W (eta s)) s := by
    have h := (clockDerivative rChi hChiCont (eta s)).comp s (hEta s)
    have heq : rChi (eta s) * V (eta s) = W (eta s) := by
      exact div_mul_cancel₀ _ (ne_of_gt (hVpos (eta s)))
    rw [heq] at h
    exact h
  have hVd := (etaSpeedDerivative u v eps P (eta s)
    (hu (eta s)) (hpos (eta s))).comp s (hEta s)
  have hWd := (chiSpeedDerivative u v P (eta s) (hu (eta s))).comp s (hEta s)
  have hAlg := accelerationAlgebra (u (eta s)) (v (eta s))
    (Real.sqrt (eps + P^2 * (u (eta s))^2)) P
    (hp (eta s)) (Real.sqrt_pos.mpr (hpos (eta s)))
  have hAlgV : etaSlope u v eps P (eta s) * V (eta s) =
    (v (eta s) / u (eta s)) * ((V (eta s))^2 + (W (eta s))^2) := hAlg.1
  have hAlgW : chiSlope u v P (eta s) * V (eta s) =
    2 * (v (eta s) / u (eta s)) * V (eta s) * W (eta s) := hAlg.2
  rw [hAlgV] at hVd
  rw [hAlgW] at hWd
  exact ⟨hVpos (eta s), hEta s, hChiDeriv, hVd, hWd,
    speedNormalization u eps P (eta s) (hpos (eta s)).le,
    momentumIdentity u P (eta s) (hp (eta s))⟩

theorem globalNullReduced (u v : ℝ → ℝ) (m M P : ℝ)
    (hm : 0 < m) (hP : 0 < P) (hu : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hb : ∀ t : ℝ, m ≤ u t ∧ u t ≤ M) :
    ∃ eta chi : ℝ → ℝ, ReducedSolution u v 0 P eta chi := by
  apply globalReducedGeodesic u v m M 0 P hm hu hb
  simpa using mul_pos (pow_pos hP 2) (pow_pos hm 2)

theorem globalTimelikeReduced (u v : ℝ → ℝ) (m M P : ℝ)
    (hm : 0 < m) (hu : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hb : ∀ t : ℝ, m ≤ u t ∧ u t ≤ M) :
    ∃ eta chi : ℝ → ℝ, ReducedSolution u v 1 P eta chi := by
  apply globalReducedGeodesic u v m M 1 P hm hu hb
  linarith [mul_nonneg (sq_nonneg P) (sq_nonneg m)]

end CyclicReducedGeodesics

#print axioms CyclicReducedGeodesics.inverseClockExists
#print axioms CyclicReducedGeodesics.speedNormalization
#print axioms CyclicReducedGeodesics.momentumIdentity
#print axioms CyclicReducedGeodesics.etaSpeedDerivative
#print axioms CyclicReducedGeodesics.chiSpeedDerivative
#print axioms CyclicReducedGeodesics.accelerationAlgebra
#print axioms CyclicReducedGeodesics.globalReducedGeodesic
#print axioms CyclicReducedGeodesics.globalNullReduced
#print axioms CyclicReducedGeodesics.globalTimelikeReduced
