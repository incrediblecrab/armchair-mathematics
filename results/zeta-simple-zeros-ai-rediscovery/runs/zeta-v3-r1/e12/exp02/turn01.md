```lean
namespace DisplacedPoints

open Filter Topology Complex

theorem exists_nonvanishing_cone (r : ℝ) (m : ℕ) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, ‖z - r‖ < d →
      |z.im| < d * |z.re - r| → ((z - r)^m * g z).re ≠ 0 := by
  let f : ℂ × ℝ → ℝ := fun p => ((1 + (p.2 : ℂ) * I)^m * g p.1).re
  have hlin : Continuous (fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * I) := by
    fun_prop
  have hc : ContinuousAt f ((r : ℂ), (0 : ℝ)) :=
    Complex.continuous_re.continuousAt.comp
      ((hlin.continuousAt.pow m).mul (hg.comp continuousAt_fst))
  have hf : f ((r : ℂ), 0) ≠ 0 := by simpa [f] using ha
  have hev : ∀ᶠ p in 𝓝 ((r : ℂ), (0 : ℝ)), f p ≠ 0 := by
    first
    | exact hc.eventually_ne hf
    | exact hc.eventually (isOpen_compl_singleton.mem_nhds hf)
    | exact hc.eventually (eventually_ne_nhds hf)
  obtain ⟨d, hd, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨d, hd, ?_⟩
  intro z hz hthin
  have hx : z.re - r ≠ 0 := by
    intro he
    rw [he, abs_zero, mul_zero] at hthin
    exact (abs_nonneg _).not_gt hthin
  have hs : |z.im / (z.re - r)| < d := by
    rwa [abs_div, div_lt_iff₀ (abs_pos.mpr hx)]
  have hw : f (z, z.im / (z.re - r)) ≠ 0 := by
    apply hball
    change max (dist z (r : ℂ)) (dist (z.im / (z.re - r)) 0) < d
    exact max_lt (by simpa [dist_eq_norm] using hz) (by simpa [Real.dist_eq] using hs)
  have hfac : z - (r : ℂ) = ((z.re - r : ℝ) : ℂ) *
      (1 + ((z.im / (z.re - r) : ℝ) : ℂ) * I) := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im] <;> field_simp [hx] <;> ring
  have heval : ((z - r)^m * g z).re =
      (z.re - r)^m * f (z, z.im / (z.re - r)) := by
    rw [hfac, mul_pow, mul_assoc, ← Complex.ofReal_pow]
    simp [f, Complex.mul_re]
  rw [heval]
  exact mul_ne_zero (pow_ne_zero _ hx) hw

end DisplacedPoints
```
