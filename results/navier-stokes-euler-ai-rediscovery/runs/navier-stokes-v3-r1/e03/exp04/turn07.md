```lean
open Set Filter Topology
namespace ZoomWindow

abbrev X := EuclideanSpace ℝ (Fin 3)

theorem zoom_vorticity_balance_at (w : X × ℝ → ℝ) (D : (X × ℝ) →L[ℝ] ℝ)
    (x₀ y : X) (T τ n F : ℝ) (r s : ℝ → ℝ)
    (hr : HasDerivAt r (-(r τ / 2)) τ) (hs : HasDerivAt s (-(s τ)) τ)
    (hw : HasFDerivAt w D (x₀ + r τ • y, T - s τ))
    (hphys : D (0,1) + n = F) :
    deriv (fun u => s u * w (x₀ + r u • y, T - s u)) τ +
      s τ * w (x₀ + r τ • y,T - s τ) + s τ * r τ / 2 * D (y,0) +
      s τ ^ 2 * n = s τ ^ 2 * F := by
  have hx := (hasDerivAt_const τ x₀).add (hr.smul_const y)
  have ht := (hasDerivAt_const τ T).sub hs
  have hp := hx.prodMk ht
  have h := (hs.mul (hw.comp_hasDerivAt τ hp)).deriv
  change deriv (fun u => s u * w (x₀ + r u • y, T - s u)) τ = _ at h
  rw [h]
  have hv : (0 + (-(r τ / 2)) • y, (0 : ℝ) - -s τ) =
      (-(r τ / 2)) • (y,(0 : ℝ)) + s τ • ((0 : X),(1 : ℝ)) := by
    apply Prod.ext <;> simp
  rw [hv, map_add, map_smul, map_smul]
  simp only [Function.comp_apply, smul_eq_mul, RingHom.id_apply]
  rw [← hphys]
  ring

theorem window_estimate {g r : ℝ → ℝ} {a h q ε η : ℝ} (hh : 0 < h)
    (hc : ContinuousOn g (Icc a (a+h)))
    (hd : DifferentiableOn ℝ g (Ioo a (a+h)))
    (hbal : ∀ c ∈ Ioo a (a+h), |deriv g c + r c| ≤ η)
    (hnear : ∀ c ∈ Ioo a (a+h), |r c - q| ≤ ε) :
    |(g (a+h) - g a) / h + q| ≤ η + ε := by
  obtain ⟨c,hc',he⟩ := exists_deriv_eq_slope g (show a < a+h by linarith) hc hd
  rw [show a+h-a=h by ring] at he
  calc
    _ = |(deriv g c + r c) + (q - r c)| := by rw [he]; ring_nf
    _ ≤ |deriv g c + r c| + |q - r c| := abs_add_le .. 
    _ ≤ η + ε := add_le_add (hbal c hc') (by rw [abs_sub_comm]; exact hnear c hc')

theorem no_trapped_window {g r : ℝ → ℝ} {a h q u : ℝ} (hh : 0 < h) (hq : q ≠ 0)
    (hc : ContinuousOn g (Icc a (a+h)))
    (hd : DifferentiableOn ℝ g (Ioo a (a+h)))
    (hbal : ∀ c ∈ Ioo a (a+h), |deriv g c + r c| ≤ |q| / 4)
    (hnear : ∀ c ∈ Ioo a (a+h), |r c - q| ≤ |q| / 4)
    (hstart : |g a - u| ≤ h * |q| / 8) :
    h * |q| / 8 < |g (a+h) - u| := by
  by_contra! hstay
  have hw := window_estimate hh hc hd hbal hnear
  have hΔ : |(g (a+h) - g a) / h| ≤ |q| / 4 := by
    rw [abs_div, abs_of_pos hh, div_le_iff₀ hh]
    linarith [abs_sub_le (g (a+h)) u (g a), abs_sub_comm u (g a)]
  have he : |q| ≤ |(g (a+h) - g a) / h + q| + |(g (a+h) - g a) / h| := by
    simpa only [add_sub_cancel_left] using
      abs_sub ((g (a+h) - g a) / h + q) ((g (a+h) - g a) / h)
  linarith [abs_pos.mpr hq]

end ZoomWindow
```
