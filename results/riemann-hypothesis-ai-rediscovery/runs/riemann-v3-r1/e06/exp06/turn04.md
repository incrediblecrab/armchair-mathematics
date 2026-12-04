```lean
open Filter
open scoped Topology

theorem hardy_no_radial_atom (v : ℕ → ℂ) (m : ℕ) {c C t : ℝ} (hc : 0 < c)
    (hlo : ∀ᶠ n : ℕ in atTop, c ≤ (n : ℝ)^m * ‖v n‖)
    (hhi : ∀ᶠ n : ℕ in atTop,
      ‖v n‖ ≤ C * (n : ℝ) * Real.exp (-(t * (2 * (n : ℝ) - 1)))) :
    t ≤ 0 := by
  by_contra! ht
  let q := Real.exp (-2 * t)
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hs : Summable (fun n : ℕ => (n : ℝ)^(m+1) * q^n) :=
    summable_pow_mul_geometric_of_norm_lt_one (m+1) hq
  have H := (hs.mul_left (C * Real.exp t)).tendsto_atTop_zero
  have hex (n : ℕ) : Real.exp (-(t * (2 * (n : ℝ) - 1))) = Real.exp t * q^n := by
    dsimp only [q]
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have hev : ∀ᶠ n : ℕ in atTop, c ≤ (C * Real.exp t) * ((n : ℝ)^(m+1) * q^n) := by
    filter_upwards [hlo, hhi] with n hl hh
    calc
      c ≤ _ := hl
      _ ≤ (n : ℝ)^m * (C * (n : ℝ) * Real.exp (-(t * (2 * (n : ℝ) - 1)))) :=
        mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by rw [hex, pow_succ]; ring
  exact hc.not_ge (le_of_tendsto H hev)

noncomputable def hardyRadialPoint (u : ℂ) (n : ℕ) : ℂ :=
  u - (((n : ℝ)⁻¹ : ℝ) : ℂ) * u

theorem hardy_no_atom_at_finite_order {u : ℂ} (hu : ‖u‖ = 1)
    (F G : ℂ → ℂ) (m : ℕ) (hG : ContinuousAt G u) (hGu : G u ≠ 0)
    (hfac : ∀ᶠ z in 𝓝 u, F z = (z-u)^m * G z) {C t : ℝ}
    (hhi : ∀ᶠ n : ℕ in atTop, ‖F (hardyRadialPoint u n)‖ ≤
      C * (n : ℝ) * Real.exp (-(t * (2 * (n : ℝ) - 1)))) : t ≤ 0 := by
  have hi : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hi' : Tendsto (fun n : ℕ => (((n : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp hi
  have hr : Tendsto (hardyRadialPoint u) atTop (𝓝 u) := by
    simpa [hardyRadialPoint] using
      (tendsto_const_nhds (x := u)).sub (hi'.mul (tendsto_const_nhds (x := u)))
  have hp := norm_pos_iff.mpr hGu
  have hpos : 0 < ‖G u‖ / 2 := by linarith
  apply hardy_no_radial_atom (fun n => F (hardyRadialPoint u n)) m hpos _ hhi
  have hg := ((hG.tendsto.comp hr).norm).eventually
    (lt_mem_nhds (show ‖G u‖ / 2 < ‖G u‖ by linarith))
  filter_upwards [hr.eventually hfac, hg, eventually_gt_atTop (0 : ℕ)] with n he hn hn0
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn0
  have hd : ‖hardyRadialPoint u n - u‖ = (n : ℝ)⁻¹ := by
    rw [show hardyRadialPoint u n - u = -((((n : ℝ)⁻¹ : ℝ) : ℂ) * u) by
      unfold hardyRadialPoint; ring, norm_neg, norm_mul, hu, mul_one]
    simp [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn')]
  rw [he, norm_mul, norm_pow, hd, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn'.ne',
    one_pow, one_mul]
  exact le_of_lt hn

#find riemannZeta _ = ∑' _ : ℕ, _
```
