```lean
namespace DerivativePencil

open Polynomial Filter Topology

noncomputable def value (P : ℝ[X]) (z : ℂ) : ℂ :=
  (P.map (algebraMap ℝ ℂ)).eval z

theorem value_real (P : ℝ[X]) (r : ℝ) :
    value P (r : ℂ) = Complex.ofReal (P.eval r) := by
  change (P.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) r) =
    (algebraMap ℝ ℂ) (P.eval r)
  first
  | induction P using Polynomial.induction_on' <;> simp_all
  | rw [Polynomial.eval_map]; exact?

theorem continuous_value (P : ℝ[X]) : Continuous (value P) := by
  unfold value
  exact Polynomial.continuous _

theorem upper_near_real_root {U V : ℝ[X]} {r a : ℝ}
    (hU : U.eval r = 0) (hd : U.derivative.eval r ≠ 0)
    (hV : V.eval r = a * U.derivative.eval r) (ha : 0 < a) :
    ∃ G : ℂ → ℂ, ContinuousAt G (r : ℂ) ∧ G (r : ℂ) = (a : ℂ) ∧
      ∀ᶠ z in 𝓝 (r : ℂ), ∀ t : ℝ,
        value U z - (t : ℂ) * Complex.I * value V z = 0 →
          z - (r : ℂ) = (t : ℂ) * Complex.I * G z ∧ (0 < t → 0 < z.im) := by
  obtain ⟨W, hW⟩ : X - C r ∣ U := Polynomial.dvd_iff_isRoot.mpr hU
  have hw : W.eval r = U.derivative.eval r := by
    rw [hW, derivative_mul]
    simp
  have hWc : value W (r : ℂ) ≠ 0 := by
    rw [value_real]
    exact_mod_cast (hw ▸ hd : W.eval r ≠ 0)
  have hfactor (z : ℂ) : value U z = (z - (r : ℂ)) * value W z := by
    rw [hW]
    simp [value]
  let G := fun z : ℂ => value V z / value W z
  have hc : ContinuousAt G (r : ℂ) :=
    (continuous_value V).continuousAt.div (continuous_value W).continuousAt hWc
  have hgr : G (r : ℂ) = (a : ℂ) := by
    apply (div_eq_iff hWc).mpr
    simp only [value_real, hV, hw, Complex.ofReal_mul]
  have hgrpos : 0 < (G (r : ℂ)).re := by simpa [hgr] using ha
  have hpos : ∀ᶠ z in 𝓝 (r : ℂ), 0 < (G z).re :=
    (Complex.continuous_re.continuousAt.comp hc).tendsto.eventually (lt_mem_nhds hgrpos)
  have hn : ∀ᶠ z in 𝓝 (r : ℂ), value W z ≠ 0 :=
    (continuous_value W).continuousAt.tendsto.eventually_ne hWc
  refine ⟨G, hc, hgr, ?_⟩
  filter_upwards [hpos, hn] with z hp hnz
  intro t hz
  have he : z - (r : ℂ) = (t : ℂ) * Complex.I * G z := by
    dsimp only [G]
    rw [← mul_div_assoc, eq_div_iff hnz, ← hfactor]
    exact sub_eq_zero.mp hz
  refine ⟨he, fun ht => ?_⟩
  have him : z.im = t * (G z).re := by
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im he
  rw [him]
  exact mul_pos ht hp

theorem analytic_pencil_factor {F : ℂ → ℂ} {r : ℂ} {m : ℕ}
    (hF : AnalyticAt ℂ F r) (hm : analyticOrderAt F r = ((m + 1 : ℕ) : ℕ∞)) :
    ∃ A B : ℂ → ℂ, AnalyticAt ℂ A r ∧ A r ≠ 0 ∧ AnalyticAt ℂ B r ∧
      B r = ((m : ℂ) + 1) * A r ∧
      ∀ᶠ z in 𝓝 r, ∀ w : ℂ,
        F z - w * deriv F z = (z-r)^m * ((z-r)*A z - w*B z) := by
  obtain ⟨A, hA, hu, he⟩ := hF.analyticOrderAt_eq_natCast.mp hm
  simp only [smul_eq_mul] at he
  let B := fun z : ℂ => ((m : ℂ) + 1) * A z + (z-r) * deriv A z
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hk : AnalyticAt ℂ (fun _ : ℂ => (m : ℂ) + 1) r := analyticAt_const
  refine ⟨A, B, hA, hu, (hk.mul hA).add (ht.mul hA.deriv), by simp [B], ?_⟩
  filter_upwards [he, he.deriv, hA.eventually_analyticAt] with z hz hdz haz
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

end DerivativePencil
```
