```lean
theorem volterra_accretive_resolvent_bound
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : H →L[ℂ] H) (hA : ∀ w, 0 ≤ (inner ℂ w (A w)).re)
    (s : ℝ) (hs : 0 ≤ s) (w : H) :
    ‖w‖ ≤ ‖w + (s : ℂ) • A w‖ := by
  let v := w + (s : ℂ) • A w
  have hself : (inner ℂ w w).re = ‖w‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hpair : (inner ℂ w v).re = ‖w‖ ^ 2 + s * (inner ℂ w (A w)).re := by
    simp only [v, inner_add_right, inner_smul_right, Complex.add_re, hself,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h := ((le_abs_self (inner ℂ w v).re).trans
    (Complex.abs_re_le_norm _)).trans (norm_inner_le_norm w v)
  rw [hpair] at h
  change ‖w‖ ≤ ‖v‖
  by_contra! hn
  have hp := lt_of_le_of_lt (norm_nonneg v) hn
  nlinarith [mul_lt_mul_of_pos_left hn hp, mul_nonneg hs (hA w)]

open Filter Topology in
theorem volterra_resolvent_test_stability
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A : ℕ → H →L[ℂ] H) (T : H →L[ℂ] H)
    (hacc : ∀ n w, 0 ≤ (inner ℂ w (A n w)).re)
    (s : ℝ) (hs : 0 ≤ s) (u v : H) (z : ℕ → H)
    (hA : Tendsto (fun n => A n v) atTop (𝓝 (T v)))
    (hv : v + (s : ℂ) • T v = u)
    (hz : ∀ n, z n + (s : ℂ) • A n (z n) = u) :
    Tendsto z atTop (𝓝 v) := by
  have he (n : ℕ) : z n - v + (s : ℂ) • A n (z n - v) =
      (s : ℂ) • (T v - A n v) := by
    rw [map_sub, smul_sub, smul_sub]
    calc
      _ = (z n + (s : ℂ) • A n (z n)) - v - (s : ℂ) • A n v := by abel
      _ = _ := by rw [hz, ← hv]; abel
  have hlim : Tendsto (fun n => ‖(s : ℂ) • (T v - A n v)‖) atTop (𝓝 0) := by
    simpa only [sub_self, smul_zero, norm_zero] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ => (s : ℂ)) atTop (𝓝 (s : ℂ))).smul
        ((tendsto_const_nhds : Tendsto (fun _ : ℕ => T v) atTop (𝓝 (T v))).sub hA)).norm
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
  simpa only [he n] using volterra_accretive_resolvent_bound (A n) (hacc n) s hs (z n - v)

open Filter Topology in
theorem volterra_fixed_test_of_schur_product
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (s : ℝ) (hs : 0 < s) (p z : ℕ → H) (v : H) (massTest : ℂ)
    (hp : ∀ n, ‖p n‖ ≤ 1) (hz : Tendsto z atTop (𝓝 v))
    (hprod : Tendsto (fun n => 1 - (s : ℂ) * inner ℂ (p n) (z n)) atTop
      (𝓝 (1 - (s : ℂ) * massTest))) :
    Tendsto (fun n => inner ℂ (p n) v) atTop (𝓝 massTest) := by
  let f (w : ℂ) := (1 - w) / (s : ℂ)
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have undo (w : ℂ) : f (1 - (s : ℂ) * w) = w := by
    dsimp [f]
    field_simp [hne]
    <;> ring
  have htest : Tendsto (fun n => inner ℂ (p n) (z n)) atTop (𝓝 massTest) := by
    simpa only [Function.comp_def, undo] using (hc.tendsto _).comp hprod
  have herr : Tendsto (fun n => inner ℂ (p n) (z n - v)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hz)
    simpa only [one_mul] using (norm_inner_le_norm (p n) (z n - v)).trans
      (mul_le_mul_of_nonneg_right (hp n) (norm_nonneg _))
  simpa only [inner_sub_right, sub_sub_cancel, sub_zero] using htest.sub herr
```
