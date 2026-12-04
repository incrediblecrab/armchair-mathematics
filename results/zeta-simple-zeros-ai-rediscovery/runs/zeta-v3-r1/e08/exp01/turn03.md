```lean
namespace FirstZeroDisk

theorem unique_fixed_point_on_disk {f : ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hc : ‖f c - c‖ ≤ r / 2)
    (hcont : ContinuousOn f (Metric.closedBall c r))
    (hlip : ∀ x ∈ Metric.closedBall c r, ∀ y ∈ Metric.closedBall c r,
      ‖f x - f y‖ ≤ ‖x - y‖ / 2) :
    ∃! x, x ∈ Metric.closedBall c r ∧ f x = x := by
  have hcD : c ∈ Metric.closedBall c r := by simpa using hr
  have hmap (x : ℂ) (hx : x ∈ Metric.closedBall c r) :
      f x ∈ Metric.closedBall c r := by
    have hxc : ‖x - c‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖f x - c‖ ≤ ‖f x - f c‖ + ‖f c - c‖ := by
        simpa only [dist_eq_norm] using dist_triangle (f x) (f c) c
      _ ≤ r := by linarith [hlip x hx c hcD]
  obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn ⟨c, hcD⟩
    (show ContinuousOn (fun y => ‖f y - y‖) (Metric.closedBall c r) from
      (hcont.sub continuousOn_id).norm)
  have hm : ‖f x - x‖ ≤ ‖f (f x) - f x‖ := hmin (hmap x hx)
  have hfx : f x = x := sub_eq_zero.mp (norm_eq_zero.mp (by
    linarith [hlip (f x) (hmap x hx) x hx, norm_nonneg (f x - x)]))
  refine ⟨x, ⟨hx, hfx⟩, ?_⟩
  rintro y ⟨hy, hfy⟩
  have h := hlip y hy x hx
  rw [hfy, hfx] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (y - x)]))

noncomputable def center : ℂ := ⟨1 / 2, 14134725 / 1000000⟩
noncomputable def disk : Set ℂ := Metric.closedBall center (1 / 10000)

theorem reflect_mem {z : ℂ} (hz : z ∈ disk) : 1 - (starRingEnd ℂ) z ∈ disk := by
  have he : (1 - (starRingEnd ℂ) z) - center = -((starRingEnd ℂ) (z - center)) := by
    apply Complex.ext <;> simp [center] <;> ring
  rw [disk, Metric.mem_closedBall, dist_eq_norm, he, norm_neg]
  have hn : ‖(starRingEnd ℂ) (z - center)‖ = ‖z - center‖ := by
    first | exact Complex.norm_conj _ | exact norm_star _
  rw [hn]
  simpa only [disk, Metric.mem_closedBall, dist_eq_norm] using hz

theorem ne_one_of_mem {z : ℂ} (hz : z ∈ disk) : z ≠ 1 := by
  rintro rfl
  have hb : ‖(1 : ℂ) - center‖ ≤ 1 / 10000 := by
    simpa only [disk, Metric.mem_closedBall, dist_eq_norm] using hz
  have h := (Complex.abs_re_le_norm ((1 : ℂ) - center)).trans hb
  norm_num [center, Complex.sub_re] at h

theorem simple_zero_of_bounds
    (hval : ‖riemannZeta center‖ < 1 / 25000)
    (hder : ∀ z ∈ disk, ‖deriv riemannZeta z - 4 / 5‖ ≤ 2 / 5)
    (hreflect : ∀ z ∈ disk, riemannZeta z = 0 → riemannZeta (1 - (starRingEnd ℂ) z) = 0) :
    ∃ ρ ∈ disk, IsNontrivialZero ρ ∧ ρ.re = 1 / 2 ∧ analyticOrderAt riemannZeta ρ = 1 := by
  let F : ℂ → ℂ := fun z => z - (5 / 4 : ℂ) * riemannZeta z
  have hF (z : ℂ) (hz : z ∈ disk) :
      HasDerivAt F (1 - (5 / 4 : ℂ) * deriv riemannZeta z) z := by
    have hd := ((differentiableAt_riemannZeta (ne_one_of_mem hz)).hasDerivAt.const_mul
      (5 / 4 : ℂ))
    have hi : HasDerivAt (fun w : ℂ => w) (1 : ℂ) z := hasDerivAt_id z
    first
    | exact hi.fun_sub hd
    | simpa only [Pi.sub_def, F] using hi.sub hd
    | convert hi.sub hd using 1
    | exact hi.sub hd
  have hq : ‖(5 / 4 : ℂ)‖ = (5 / 4 : ℝ) := by norm_num [norm_div]
  have hb (z : ℂ) (hz : z ∈ disk) : ‖deriv F z‖ ≤ 1 / 2 := by
    have he (w : ℂ) : 1 - (5 / 4 : ℂ) * w = -(5 / 4 : ℂ) * (w - 4 / 5) := by ring
    rw [(hF z hz).deriv, he, norm_mul, norm_neg, hq]
    linarith [hder z hz]
  have hc : ‖F center - center‖ ≤ (1 / 10000 : ℝ) / 2 := by
    have he : F center - center = -((5 / 4 : ℂ) * riemannZeta center) := by dsimp [F]; ring
    rw [he, norm_neg, norm_mul, hq]
    linarith
  have hlip (x : ℂ) (hx : x ∈ disk) (y : ℂ) (hy : y ∈ disk) :
      ‖F x - F y‖ ≤ ‖x - y‖ / 2 := by
    have H := Convex.norm_image_sub_le_of_norm_deriv_le (s := disk)
      (fun z hz => (hF z hz).differentiableAt) hb (convex_closedBall _ _) hy hx
    linarith only [H]
  obtain ⟨ρ, ⟨hρ, hfρ⟩, huniq⟩ := unique_fixed_point_on_disk (by norm_num) hc
    (fun z hz => (hF z hz).continuousAt.continuousWithinAt) hlip
  have hiff (z : ℂ) : F z = z ↔ riemannZeta z = 0 := by
    constructor
    · intro h
      change z - (5 / 4 : ℂ) * riemannZeta z = z at h
      have hzero : (5 / 4 : ℂ) * riemannZeta z = 0 := by linear_combination -h
      exact (mul_eq_zero.mp hzero).resolve_left (by norm_num)
    · intro h
      simp [F, h]
  have hzero := (hiff ρ).mp hfρ
  have hfix : 1 - (starRingEnd ℂ) ρ = ρ :=
    huniq _ ⟨reflect_mem hρ, (hiff _).mpr (hreflect ρ hρ hzero)⟩
  have hre : ρ.re = 1 / 2 := by
    have h := congrArg Complex.re hfix
    simp at h
    linarith
  have hn : deriv riemannZeta ρ ≠ 0 := by
    intro hd
    have h := hder ρ hρ
    rw [hd, zero_sub, norm_neg] at h
    norm_num [norm_div] at h
  have ha : AnalyticAt ℂ riemannZeta ρ := by
    have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
      fun z hz => (differentiableAt_riemannZeta (by simpa using hz)).differentiableWithinAt
    first
    | exact analyticAt_riemannZeta (ne_one_of_mem hρ)
    | exact hd.analyticAt (isOpen_compl_singleton.mem_nhds (ne_one_of_mem hρ))
    | exact (hd.analyticOnNhd isOpen_compl_singleton) ρ (ne_one_of_mem hρ)
  exact ⟨ρ, hρ, ⟨hzero, by rw [hre]; norm_num, by rw [hre]; norm_num⟩, hre,
    ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero hzero hn⟩

end FirstZeroDisk
```
