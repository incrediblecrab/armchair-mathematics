```lean
namespace DisplacedPoints

open Filter Topology Complex

theorem exists_nonvanishing_cone (r : ℝ) (m : ℕ) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℂ, ‖z - r‖ < d →
      |z.im| < d * |z.re - r| → ((z - r)^m * g z).re ≠ 0 := by
  let p₀ : ℂ × ℝ := ((r : ℂ), 0)
  let f : ℂ × ℝ → ℝ := fun p => ((1 + (p.2 : ℂ) * I)^m * g p.1).re
  have hlin : Continuous (fun p : ℂ × ℝ => 1 + (p.2 : ℂ) * I) := by
    fun_prop
  have hg₁ : ContinuousAt (fun p : ℂ × ℝ => g p.1) p₀ :=
    (show ContinuousAt g p₀.1 from hg).comp
      (show ContinuousAt (Prod.fst : ℂ × ℝ → ℂ) p₀ from continuousAt_fst)
  have hc : ContinuousAt f p₀ :=
    Complex.continuous_re.continuousAt.comp ((hlin.continuousAt.pow m).mul hg₁)
  have hf : f p₀ ≠ 0 := by simpa [f, p₀] using ha
  have hev : ∀ᶠ p in 𝓝 p₀, f p ≠ 0 := hc.eventually_ne hf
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
    exact max_lt (by rwa [dist_eq_norm]) (by rwa [Real.dist_eq, sub_zero])
  have hfac : z - (r : ℂ) = ((z.re - r : ℝ) : ℂ) *
      (1 + ((z.im / (z.re - r) : ℝ) : ℂ) * I) := by
    apply Complex.ext <;>
      simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        zero_mul, mul_zero, mul_one, sub_zero, zero_add, add_zero] <;>
      field_simp [hx] <;> ring
  have heval : ((z - r)^m * g z).re =
      (z.re - r)^m * f (z, z.im / (z.re - r)) := by
    rw [hfac, mul_pow, mul_assoc, ← Complex.ofReal_pow]
    simp only [f, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [heval]
  exact mul_ne_zero (pow_ne_zero _ hx) hw

theorem multiple_root_bound (r : ℝ) {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ (z : ℂ) (η : ℝ), ‖z-r‖ < R →
      (z-r)^m * g z = (η : ℂ)*I → |η| ≤ C * |z.im|^2 := by
  obtain ⟨d, hd, hcone⟩ := exists_nonvanishing_cone r m hg ha
  have hloc : ∀ᶠ z in 𝓝 (r : ℂ), ‖g z‖ < ‖g r‖ + 1 :=
    hg.norm.eventually (Iio_mem_nhds (by linarith : ‖g r‖ < ‖g r‖ + 1))
  obtain ⟨b, hb, hball⟩ := Metric.eventually_nhds_iff.mp hloc
  refine ⟨min d (min b 1), (1/d+1)^2 * (‖g r‖+1),
    lt_min hd (lt_min hb zero_lt_one), by positivity, ?_⟩
  intro z η hz he
  obtain ⟨hzd, hzb, hz₁⟩ := (show ‖z-(r:ℂ)‖ < d ∧ ‖z-(r:ℂ)‖ < b ∧
      ‖z-(r:ℂ)‖ < 1 by simpa only [lt_min_iff] using hz)
  have hgB : ‖g z‖ < ‖g r‖+1 := hball (by rwa [dist_eq_norm])
  have hzero : ((z-r)^m * g z).re = 0 := by rw [he]; simp
  have hy : d * |z.re-r| ≤ |z.im| :=
    le_of_not_gt (fun ht => hcone z hzd ht hzero)
  have hx : |z.re-r| ≤ |z.im| / d := (le_div_iff₀ hd).mpr (by rwa [mul_comm])
  have htri (w : ℂ) : ‖w‖ ≤ |w.re| + |w.im| := calc
    ‖w‖ = ‖(w.re : ℂ) + (w.im : ℂ) * I‖ := congrArg norm (Complex.re_add_im w).symm
    _ ≤ ‖(w.re : ℂ)‖ + ‖(w.im : ℂ) * I‖ := norm_add_le _ _
    _ = _ := by simp [norm_mul, Real.norm_eq_abs]
  have hnorm : ‖z-(r:ℂ)‖ ≤ (1/d+1)*|z.im| := calc
    _ ≤ |z.re-r| + |z.im| := by
      simpa only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
        sub_zero] using htri (z - (r : ℂ))
    _ ≤ |z.im| / d + |z.im| := add_le_add_right hx _
    _ = _ := by ring
  have hp : ‖z-(r:ℂ)‖^m ≤ ‖z-(r:ℂ)‖^2 := by
    first
    | exact pow_le_pow_of_le_one (norm_nonneg _) hz₁.le hm
    | rw [show m = 2 + (m-2) by omega, pow_add]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) hz₁.le)
  have hsq : ‖z-(r:ℂ)‖^2 ≤ ((1/d+1)*|z.im|)^2 := by gcongr
  calc
    |η| = ‖z-(r:ℂ)‖^m * ‖g z‖ := by
      simpa [norm_mul, norm_pow, Real.norm_eq_abs] using (congrArg norm he).symm
    _ ≤ ((1/d+1)*|z.im|)^2 * (‖g r‖+1) :=
      mul_le_mul (hp.trans hsq) hgB.le (norm_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem multiple_root_exclusion (r : ℝ) {m : ℕ} (hm : 2 ≤ m) {g : ℂ → ℂ}
    (hg : ContinuousAt g (r : ℂ)) (ha : (g r).re ≠ 0) :
    ∃ R δ : ℝ, 0 < R ∧ 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → ∀ z : ℂ,
      ‖z-r‖ < R → |z.im| ≤ t^2 → (z-r)^m * g z ≠ ((t^3 : ℝ) : ℂ)*I := by
  obtain ⟨R, C, hR, hC, H⟩ := multiple_root_bound r hm hg ha
  refine ⟨R, 1/C, hR, by positivity, ?_⟩
  intro t ht hδ z hz hthin he
  have hbound := H z (t^3) hz he
  rw [abs_of_pos (pow_pos ht 3)] at hbound
  have hs : |z.im|^2 ≤ (t^2)^2 := by gcongr
  have hh := hbound.trans (mul_le_mul_of_nonneg_left hs hC.le)
  have hc : t*C < 1 := (lt_div_iff₀ hC).mp hδ
  nlinarith only [mul_lt_mul_of_pos_right hc (pow_pos ht 3), hh]

section
example : True := by
  try have inv := @HasStrictDerivAt.localInverse
  try have leftInv := @HasStrictDerivAt.eventually_left_inverse
  try have rightInv := @HasStrictDerivAt.eventually_right_inverse
  try have invDeriv := @HasStrictDerivAt.to_localInverse
  try have equivDeriv := @HasStrictDerivAt.hasStrictFDerivAt_equiv
  try have chart := @HasStrictFDerivAt.toOpenPartialHomeomorph
  trace_state
  trivial
end

end DisplacedPoints
```
