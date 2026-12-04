```lean
namespace DerivativePencil

open Polynomial Filter Topology

noncomputable def value (P : ℝ[X]) (z : ℂ) : ℂ :=
  (P.map (algebraMap ℝ ℂ)).eval z

theorem value_real (P : ℝ[X]) (r : ℝ) :
    value P (r : ℂ) = Complex.ofReal (P.eval r) := by
  change (P.map (algebraMap ℝ ℂ)).eval ((algebraMap ℝ ℂ) r) =
    (algebraMap ℝ ℂ) (P.eval r)
  simp [Polynomial.eval_map]

theorem continuous_value (P : ℝ[X]) : Continuous (value P) := by
  unfold value
  first | exact Polynomial.continuous _ | fun_prop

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

end DerivativePencil
```
