import Mathlib

/-!
# Stage 6A: strict necessary NEC period threshold

For a positive inverse scale factor u, the closed FLRW null-energy
inequality is u'' + u >= 0.  This independent analysis module proves
a strict lower bound on the length of a stationary maximum-to-minimum
arc, and then on the period, with explicit extrema data.

The spacetime derivation and the sharpness (existence above the
threshold) are separate proof obligations.
-/

namespace CyclicNECPeriod

theorem monoIcc (s : ℝ) (f f' : ℝ → ℝ)
    (hd : ∀ t ∈ Set.Icc 0 s, HasDerivAt f (f' t) t)
    (hn : ∀ t ∈ Set.Icc 0 s, 0 ≤ f' t) :
    MonotoneOn f (Set.Icc 0 s) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 s)
  · intro t ht
    exact (hd t ht).continuousAt.continuousWithinAt
  · intro t ht
    exact (hd t (interior_subset ht)).hasDerivWithinAt
  · intro t ht
    exact hn t (interior_subset ht)

/-- On a nondegenerate short arc the NEC comparison is strict when
    both endpoint derivatives vanish and the final value is positive. -/
theorem strictArcComparison
    (s M m : ℝ) (u v acc : ℝ → ℝ)
    (hs : 0 < s) (hshort : s < Real.pi/2) (hm : 0 < m)
    (hu0 : u 0 = M) (hv0 : v 0 = 0)
    (hus : u s = m) (hvs : v s = 0)
    (hu : ∀ t ∈ Set.Icc 0 s, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Set.Icc 0 s, HasDerivAt v (acc t) t)
    (hnec : ∀ t ∈ Set.Icc 0 s, 0 ≤ acc t+u t) :
    M*Real.cos s < m := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 s := ⟨le_rfl, hs.le⟩
  have hsMem : s ∈ Set.Icc 0 s := ⟨hs.le, le_rfl⟩
  have hcos : ∀ t ∈ Set.Icc 0 s, 0 < Real.cos t := by
    intro t ht
    exact Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, ht.1], lt_of_le_of_lt ht.2 hshort⟩
  let F : ℝ → ℝ := fun t => v t*Real.cos t+u t*Real.sin t
  have hFd : ∀ t ∈ Set.Icc 0 s,
      HasDerivAt F ((acc t+u t)*Real.cos t) t := by
    intro t ht
    dsimp [F]
    convert ((hv t ht).mul (Real.hasDerivAt_cos t)).add
      ((hu t ht).mul (Real.hasDerivAt_sin t)) using 1 <;> ring
  have hFmono := monoIcc s F (fun t => (acc t+u t)*Real.cos t)
    hFd (fun t ht => mul_nonneg (hnec t ht) (hcos t ht).le)
  have hF0 : F 0 = 0 := by simp [F, hv0]
  have hFnonneg : ∀ t ∈ Set.Icc 0 s, 0 ≤ F t := by
    intro t ht
    have h := hFmono h0 ht ht.1
    rw [hF0] at h
    exact h
  let G : ℝ → ℝ := fun t => u t/Real.cos t
  have hGd : ∀ t ∈ Set.Icc 0 s,
      HasDerivAt G (F t/(Real.cos t)^2) t := by
    intro t ht
    dsimp [F, G]
    convert (hu t ht).div (Real.hasDerivAt_cos t)
      (ne_of_gt (hcos t ht)) using 1 <;> ring
  have hGmono := monoIcc s G (fun t => F t/(Real.cos t)^2)
    hGd (fun t ht => div_nonneg (hFnonneg t ht) (sq_nonneg _))
  have hFpos : 0 < F s := by
    have hsin : 0 < Real.sin s :=
      Real.sin_pos_of_pos_of_lt_pi hs (by linarith [Real.pi_pos])
    simpa [F, hvs, hus] using mul_pos hm hsin
  have hGstrict : G 0 < G s := by
    by_contra! h
    have heq : ∀ t ∈ Set.Icc 0 s, G t = G 0 := by
      intro t ht
      exact le_antisymm (le_trans (hGmono ht hsMem ht.2) h)
        (hGmono h0 ht ht.1)
    have hconst : HasDerivWithinAt G 0 (Set.Icc 0 s) s :=
      (hasDerivAt_const s (G 0)).hasDerivWithinAt.congr heq (heq s hsMem)
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc 0 s) s :=
      uniqueDiffOn_Icc hs s hsMem
    have hz := hconst.derivWithin huniq
    have hd := (hGd s hsMem).hasDerivWithinAt.derivWithin huniq
    have hc := hcos s hsMem
    have hpos : 0 < F s/(Real.cos s)^2 :=
      div_pos hFpos (by positivity)
    linarith
  have hG0 : G 0 = M := by simp [G, hu0]
  have hGs : G s = m/Real.cos s := by simp [G, hus]
  rw [hG0, hGs] at hGstrict
  exact (lt_div_iff₀ (hcos s hsMem)).mp hGstrict

/-- Strict minimum length of a stationary descending arc (monotonicity
    of u itself is not assumed). -/
theorem necArcTime
    (s M m : ℝ) (u v acc : ℝ → ℝ)
    (hs : 0 < s) (hm : 0 < m) (hmM : m < M)
    (hu0 : u 0 = M) (hv0 : v 0 = 0)
    (hus : u s = m) (hvs : v s = 0)
    (hu : ∀ t ∈ Set.Icc 0 s, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Set.Icc 0 s, HasDerivAt v (acc t) t)
    (hnec : ∀ t ∈ Set.Icc 0 s, 0 ≤ acc t+u t) :
    Real.arccos (m/M) < s := by
  have hM : 0 < M := lt_trans hm hmM
  have hr0 : 0 < m/M := div_pos hm hM
  have hr1 : m/M ≤ 1 := (div_le_iff₀ hM).mpr (by simpa using hmM.le)
  have htheta : Real.arccos (m/M) < Real.pi/2 :=
    Real.arccos_lt_pi_div_two.mpr hr0
  by_cases hshort : s < Real.pi/2
  · have hcomp := strictArcComparison s M m u v acc hs hshort hm
      hu0 hv0 hus hvs hu hv hnec
    have hc : Real.cos s < m/M :=
      (lt_div_iff₀ hM).mpr (by simpa [mul_comm] using hcomp)
    by_contra! h
    have hco := Real.cos_le_cos_of_nonneg_of_le_pi hs.le
      (show Real.arccos (m/M) ≤ Real.pi by linarith [Real.pi_pos]) h
    rw [Real.cos_arccos (by linarith : -1 ≤ m/M) hr1] at hco
    linarith
  · exact lt_of_lt_of_le htheta (not_lt.mp hshort)

/-- Reverse an arc while preserving the NEC differential inequality. -/
theorem reverseArc
    (L s : ℝ) (u v acc : ℝ → ℝ) (hs : 0 < s) (hsL : s < L)
    (hu : ∀ t ∈ Set.Icc 0 L, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Set.Icc 0 L, HasDerivAt v (acc t) t)
    (hnec : ∀ t ∈ Set.Icc 0 L, 0 ≤ acc t+u t) :
    (∀ t ∈ Set.Icc 0 (L-s),
      HasDerivAt (fun x => u (L-x)) (-v (L-t)) t) ∧
    (∀ t ∈ Set.Icc 0 (L-s),
      HasDerivAt (fun x => -v (L-x)) (acc (L-t)) t) ∧
    (∀ t ∈ Set.Icc 0 (L-s), 0 ≤ acc (L-t)+u (L-t)) := by
  have hmem : ∀ t ∈ Set.Icc 0 (L-s), L-t ∈ Set.Icc 0 L := by
    intro t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => L-x) (-1) t := by
    convert (hasDerivAt_const t L).sub (hasDerivAt_id t) using 1 <;> (first | rfl | (funext x; rfl) | (funext x; simp [Function.comp_def, Pi.sub_apply, Pi.neg_apply, id]) | ring)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    convert (hu (L-t) (hmem t ht)).comp t (hd t) using 1 <;> (first | rfl | (funext x; rfl) | (funext x; simp [Function.comp_def, Pi.sub_apply, Pi.neg_apply, id]) | ring)
  · intro t ht
    convert ((hv (L-t) (hmem t ht)).comp t (hd t)).neg using 1 <;> (first | rfl | (funext x; rfl) | (funext x; simp [Function.comp_def, Pi.sub_apply, Pi.neg_apply, id]) | ring)
  · intro t ht
    exact hnec (L-t) (hmem t ht)

/-- Strict period necessity with explicit stationary max/min/max data.
    Both arcs individually exceed arccos(m/M). -/
theorem necPeriodLowerBound
    (L s M m : ℝ) (u v acc : ℝ → ℝ)
    (hs : 0 < s) (hsL : s < L) (hm : 0 < m) (hmM : m < M)
    (hu0 : u 0 = M) (hv0 : v 0 = 0)
    (hus : u s = m) (hvs : v s = 0)
    (huL : u L = M) (hvL : v L = 0)
    (hu : ∀ t ∈ Set.Icc 0 L, HasDerivAt u (v t) t)
    (hv : ∀ t ∈ Set.Icc 0 L, HasDerivAt v (acc t) t)
    (hnec : ∀ t ∈ Set.Icc 0 L, 0 ≤ acc t+u t) :
    2*Real.arccos (m/M) < L := by
  have hsub : Set.Icc (0 : ℝ) s ⊆ Set.Icc 0 L := by
    intro t ht
    exact ⟨ht.1, le_trans ht.2 hsL.le⟩
  have hleft := necArcTime s M m u v acc hs hm hmM
    hu0 hv0 hus hvs
    (fun t ht => hu t (hsub ht))
    (fun t ht => hv t (hsub ht))
    (fun t ht => hnec t (hsub ht))
  obtain ⟨hU, hV, hN⟩ := reverseArc L s u v acc hs hsL hu hv hnec
  have he : L-(L-s) = s := by ring
  have hright := necArcTime (L-s) M m (fun t => u (L-t))
    (fun t => -v (L-t)) (fun t => acc (L-t)) (sub_pos.mpr hsL) hm hmM
    (by simpa using huL)
    (by simp [hvL])
    (by simpa [he] using hus)
    (by simp [he, hvs])
    hU hV hN
  linarith

/-- For a normalized periodic profile with attained global extrema, the
    derivative-zero conditions follow from Fermat's theorem. -/
theorem necPeriodicProfile
    (L s M m : ℝ) (u v acc : ℝ → ℝ)
    (hs : 0 < s) (hsL : s < L) (hm : 0 < m) (hmM : m < M)
    (hu0 : u 0 = M) (hus : u s = m)
    (hper : Function.Periodic u L)
    (hb : ∀ t : ℝ, m ≤ u t ∧ u t ≤ M)
    (hu : ∀ t : ℝ, HasDerivAt u (v t) t)
    (hv : ∀ t : ℝ, HasDerivAt v (acc t) t)
    (hnec : ∀ t : ℝ, 0 ≤ acc t+u t) :
    2*Real.arccos (m/M) < L := by
  have huL : u L = M := by
    have h := hper 0
    simpa [hu0] using h
  have hmax0 : IsLocalMax u 0 := Filter.Eventually.of_forall (fun t => by
    rw [hu0]
    exact (hb t).2)
  have hmaxL : IsLocalMax u L := Filter.Eventually.of_forall (fun t => by
    rw [huL]
    exact (hb t).2)
  have hminS : IsLocalMin u s := Filter.Eventually.of_forall (fun t => by
    rw [hus]
    exact (hb t).1)
  have hv0 := hmax0.hasDerivAt_eq_zero (hu 0)
  have hvL := hmaxL.hasDerivAt_eq_zero (hu L)
  have hvs := hminS.hasDerivAt_eq_zero (hu s)
  exact necPeriodLowerBound L s M m u v acc hs hsL hm hmM hu0 hv0 hus hvs
    huL hvL (fun t _ => hu t) (fun t _ => hv t) (fun t _ => hnec t)

end CyclicNECPeriod

#print axioms CyclicNECPeriod.strictArcComparison
#print axioms CyclicNECPeriod.necArcTime
#print axioms CyclicNECPeriod.reverseArc
#print axioms CyclicNECPeriod.necPeriodLowerBound
#print axioms CyclicNECPeriod.necPeriodicProfile
