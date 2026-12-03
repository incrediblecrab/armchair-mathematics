```lean
abbrev ScreenSpace := EuclideanSpace ℝ (Fin 3)

abbrev screenDomain : Set (ScreenSpace × ℝ) := Set.univ ×ˢ Set.Ici 0

noncomputable def screenSkew (D : (ScreenSpace × ℝ) →L[ℝ] ScreenSpace)
    (a b : ScreenSpace) : ℝ :=
  inner ℝ (D (a, 0)) b - inner ℝ (D (b, 0)) a

theorem screenSkew_bound (D : (ScreenSpace × ℝ) →L[ℝ] ScreenSpace)
    (a b : ScreenSpace) :
    |screenSkew D a b| ≤ 2 * ‖D‖ * ‖a‖ * ‖b‖ := by
  have hpair (z : ScreenSpace) : ‖(z, (0 : ℝ))‖ = ‖z‖ := by
    simp [Prod.norm_def]
  have hterm (u w : ScreenSpace) :
      |inner ℝ (D (u, 0)) w| ≤ ‖D‖ * ‖u‖ * ‖w‖ := by
    calc
      _ ≤ ‖D (u, 0)‖ * ‖w‖ := by
        first
        | exact abs_real_inner_le_norm _ _
        | simpa [Real.norm_eq_abs] using
            (norm_inner_le_norm (𝕜 := ℝ) (D (u, 0)) w)
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [hpair] using D.le_opNorm (u, (0 : ℝ))) (norm_nonneg w)
  calc
    |screenSkew D a b| ≤ |inner ℝ (D (a, 0)) b| + |inner ℝ (D (b, 0)) a| := by
      simpa only [screenSkew, sub_eq_add_neg, abs_neg] using
        (abs_add_le (inner ℝ (D (a, 0)) b) (-inner ℝ (D (b, 0)) a))
    _ ≤ ‖D‖ * ‖a‖ * ‖b‖ + ‖D‖ * ‖b‖ * ‖a‖ :=
      add_le_add (hterm a b) (hterm b a)
    _ = _ := by ring

theorem screen_force_skew_bounded (f : ScreenSpace → ℝ → ScreenSpace)
    (hf : AdmissibleForce f) (a b : ScreenSpace) :
    ∃ B : ℝ, ∀ x : ScreenSpace, ∀ t : ℝ, 0 ≤ t →
      |screenSkew (fderivWithin ℝ (↿f) screenDomain (x, t)) a b| ≤ B := by
  obtain ⟨C, hC⟩ := hf.decay 1 0
  refine ⟨2 * C * ‖a‖ * ‖b‖, ?_⟩
  intro x t ht
  have hD : ‖fderivWithin ℝ (↿f) screenDomain (x, t)‖ ≤ C := by
    simpa [screenDomain] using hC x t ht
  exact (screenSkew_bound _ a b).trans (by gcongr)
```
