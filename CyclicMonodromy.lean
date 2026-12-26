import Mathlib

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

#print axioms CyclicMonodromy.productNonnegative
#print axioms CyclicMonodromy.positiveFirst
#print axioms CyclicMonodromy.fundamentalPositive
#print axioms CyclicMonodromy.wronskianDerivative
#print axioms CyclicMonodromy.determinantOne
#print axioms CyclicMonodromy.positiveEigenpair
#print axioms CyclicMonodromy.linearCombination
#print axioms CyclicMonodromy.positiveReturningSolution
