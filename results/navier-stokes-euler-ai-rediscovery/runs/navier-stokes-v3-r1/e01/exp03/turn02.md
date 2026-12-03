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
      _ ≤ ‖D (u, 0)‖ * ‖w‖ := abs_real_inner_le_norm _ _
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
  have hs : UniqueDiffOn ℝ screenDomain := by
    apply uniqueDiffOn_univ.prod
    exact?
  have hx : (x, t) ∈ screenDomain := ⟨Set.mem_univ _, ht⟩
  have hat := hs _ hx
  have hnorm :
      ‖iteratedFDerivWithin ℝ 1 (↿f) screenDomain (x, t)‖ =
      ‖fderivWithin ℝ (↿f) screenDomain (x, t)‖ := by exact?
  have hD : ‖fderivWithin ℝ (↿f) screenDomain (x, t)‖ ≤ C := by
    rw [← hnorm]
    simpa [screenDomain] using hC x t ht
  exact (screenSkew_bound _ a b).trans (by gcongr)

theorem screen_rescaling_zero (r B T : ℝ) (hT : 0 < T)
    (h : ∀ s : ℝ, 0 < s → s < T → |r| ≤ s ^ 2 * B) : r = 0 := by
  by_contra hr
  have hr' : 0 < |r| := abs_pos.mpr hr
  have hd : 0 < |B| + 1 := by positivity
  let s := min (min (T / 2) 1) (|r| / (|B| + 1))
  have hs : 0 < s := lt_min (lt_min (by linarith) zero_lt_one) (div_pos hr' hd)
  have hsT : s < T :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
  have hs1 : s ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hsr : s * (|B| + 1) ≤ |r| := (le_div_iff₀ hd).mp (min_le_right _ _)
  have hsq : s ^ 2 ≤ s := by nlinarith [mul_nonneg hs.le (sub_nonneg.mpr hs1)]
  have hb : s ^ 2 * B ≤ s * |B| :=
    (mul_le_mul_of_nonneg_left (le_abs_self B) (sq_nonneg s)).trans
      (mul_le_mul_of_nonneg_right hsq (abs_nonneg B))
  linarith [h s hs hsT]

theorem screen_obstruction (f : ScreenSpace → ℝ → ScreenSpace)
    (hf : AdmissibleForce f) (T : ℝ) (hT : 0 < T) (y a b : ScreenSpace) (r : ℝ)
    (hscale : ∀ s : ℝ, 0 < s → s < T →
      r = s ^ 2 * screenSkew
        (fderivWithin ℝ (↿f) screenDomain (Real.sqrt s • y, T - s)) a b) :
    r = 0 := by
  obtain ⟨B, hB⟩ := screen_force_skew_bounded f hf a b
  apply screen_rescaling_zero r B T hT
  intro s hs hsT
  rw [hscale s hs hsT, abs_mul, abs_of_nonneg (sq_nonneg s)]
  exact mul_le_mul_of_nonneg_left (hB _ _ (sub_nonneg.mpr hsT.le)) (sq_nonneg s)
```
