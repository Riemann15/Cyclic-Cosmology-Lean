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