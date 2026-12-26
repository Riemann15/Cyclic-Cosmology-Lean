import Mathlib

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
