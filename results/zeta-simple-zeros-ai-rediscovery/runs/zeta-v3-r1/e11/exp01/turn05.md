```lean
namespace DerivativePencil

open Polynomial Filter Topology

theorem analytic_pencil_factor {F : ℂ → ℂ} {r : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F r) (hm : analyticOrderAt F r = ((m + 1 : ℕ) : ℕ∞)) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A r ∧ A r ≠ 0 ∧ AnalyticAt ℂ B r ∧
      B r = ((m : ℂ) + 1) * A r ∧
      ∀ᶠ z in 𝓝 r, ∀ w : ℂ,
        F z - w * deriv F z = (z-r)^m * ((z-r)*A z - w*B z) := by
  obtain ⟨A, hA, hu, he⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  have he' : F =ᶠ[𝓝 r] (fun z : ℂ => (z-r)^(m+1) * A z) := by
    simpa only [smul_eq_mul] using he
  let B := fun z : ℂ => ((m : ℂ) + 1) * A z + (z-r) * deriv A z
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hk : AnalyticAt ℂ (fun _ : ℂ => (m : ℂ) + 1) r := analyticAt_const
  refine ⟨A, B, hA, hu, (hk.mul hA).add (ht.mul hA.deriv), by simp [B], ?_⟩
  filter_upwards [he', he'.deriv, hA.eventually_analyticAt] with z hz hdz haz
  have hd : HasDerivAt (fun u : ℂ => u-r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  have hdF : deriv F z = (z-r)^m * B z := by
    calc
      _ = deriv (fun u : ℂ => (u-r)^(m+1)*A u) z := hdz
      _ = _ := ((hd.pow (m+1)).mul haz.differentiableAt.hasDerivAt).deriv
      _ = _ := by simp [B, pow_succ] <;> ring
  intro w
  rw [hz, hdF, pow_succ]
  ring

theorem analytic_pencil_boundary_order {F : ℂ → ℂ} {r w : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F r) (hm : analyticOrderAt F r = ((m + 1 : ℕ) : ℕ∞))
    (hw : w ≠ 0) :
    analyticOrderAt (fun z => F z - w * deriv F z) r = (m : ℕ∞) := by
  obtain ⟨A, B, hA, hu, hB, hBr, he⟩ := analytic_pencil_factor hF hm
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => w) r := analyticAt_const
  have hk : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hQ : AnalyticAt ℂ (fun z => F z - w * deriv F z) r :=
    hF.sub (hc.mul hF.deriv)
  apply hQ.analyticOrderAt_eq_natCast.mpr
  refine ⟨fun z => (z-r)*A z - w*B z, (ht.mul hA).sub (hc.mul hB),
    by simp [hBr, hw, hk, hu], ?_⟩
  filter_upwards [he] with z hz
  exact hz w

theorem analytic_pencil_coordinate {F : ℂ → ℂ} {r : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F r) (hm : analyticOrderAt F r = ((m + 1 : ℕ) : ℕ∞)) :
    ∃ H B : ℂ → ℂ, AnalyticAt ℂ H r ∧ H r = 0 ∧
      HasDerivAt H (((m : ℂ) + 1)⁻¹) r ∧ AnalyticAt ℂ B r ∧ B r ≠ 0 ∧
      ∀ᶠ z in 𝓝 r, ∀ w : ℂ,
        F z - w * deriv F z = (z-r)^m * B z * (H z - w) := by
  obtain ⟨A, B, hA, hu, hB, hBr, he⟩ := analytic_pencil_factor hF hm
  have hk : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have hB0 : B r ≠ 0 := by rw [hBr]; exact mul_ne_zero hk hu
  let H := fun z : ℂ => (z-r) * (A z / B z)
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hq : AnalyticAt ℂ (fun z : ℂ => A z / B z) r := hA.div hB hB0
  have hd : HasDerivAt (fun z : ℂ => z-r) 1 r := by
    simpa using (hasDerivAt_id r).sub_const r
  have hval : A r / B r = ((m : ℂ) + 1)⁻¹ := by
    rw [hBr]
    field_simp [hk, hu] <;> ring
  refine ⟨H, B, ht.mul hq, by simp [H], ?_, hB, hB0, ?_⟩
  · simpa [H, hval] using hd.mul hq.differentiableAt.hasDerivAt
  · have hn : ∀ᶠ z in 𝓝 r, B z ≠ 0 := hB.continuousAt.tendsto.eventually_ne hB0
    filter_upwards [he, hn] with z hz hBz
    intro w
    rw [hz w]
    dsimp only [H]
    field_simp [hBz] <;> ring

theorem analytic_pencil_upper {F : ℂ → ℂ} {r : ℝ} {m : ℕ}
    (hF : AnalyticAt ℂ F (r : ℂ))
    (hm : analyticOrderAt F (r : ℂ) = ((m + 1 : ℕ) : ℕ∞)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G (r : ℂ) ∧ G (r : ℂ) = (m : ℂ) + 1 ∧
      ∀ᶠ z in 𝓝 (r : ℂ), ∀ t : ℝ, 0 < t → z ≠ (r : ℂ) →
        F z - (t : ℂ) * Complex.I * deriv F z = 0 →
          z - (r : ℂ) = (t : ℂ) * Complex.I * G z ∧ 0 < z.im := by
  obtain ⟨A, B, hA, hu, hB, hBr, he⟩ := analytic_pencil_factor hF hm
  let G := fun z : ℂ => B z / A z
  have hG : AnalyticAt ℂ G (r : ℂ) := hB.div hA hu
  have hGr : G (r : ℂ) = (m : ℂ) + 1 := (div_eq_iff hu).mpr hBr
  have hp : 0 < (G (r : ℂ)).re := by
    simpa [hGr] using (show 0 < (m : ℝ) + 1 by positivity)
  have hpos : ∀ᶠ z in 𝓝 (r : ℂ), 0 < (G z).re :=
    (Complex.continuous_re.continuousAt.comp hG.continuousAt).tendsto.eventually (lt_mem_nhds hp)
  have hn : ∀ᶠ z in 𝓝 (r : ℂ), A z ≠ 0 := hA.continuousAt.tendsto.eventually_ne hu
  refine ⟨G, hG, hGr, ?_⟩
  filter_upwards [he, hpos, hn] with z hz hpz hAz
  intro t ht hzr hz0
  rw [hz ((t : ℂ) * Complex.I)] at hz0
  have hres := (mul_eq_zero.mp hz0).resolve_left (pow_ne_zero m (sub_ne_zero.mpr hzr))
  have heq : z - (r : ℂ) = (t : ℂ) * Complex.I * G z := by
    dsimp only [G]
    rw [← mul_div_assoc, eq_div_iff hAz]
    exact sub_eq_zero.mp hres
  have him : z.im = t * (G z).re := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im heq
  exact ⟨heq, him.symm ▸ mul_pos ht hpz⟩

theorem crossing_wronskian_pos {U V : ℝ[X]} {r t a : ℝ}
    (hu : U.eval r = 0) (hd : U.derivative.eval r ≠ 0)
    (hv : V.eval r = a * U.derivative.eval r) (ha : 0 < a) (ht : 0 < t) :
    0 < U.eval r * (-t * V.derivative.eval r) -
      (-t * V.eval r) * U.derivative.eval r := by
  rw [hu, hv]
  have hs : 0 < (U.derivative.eval r)^2 := by positivity
  nlinarith only [mul_pos (mul_pos ht ha) hs]

end DerivativePencil
```
