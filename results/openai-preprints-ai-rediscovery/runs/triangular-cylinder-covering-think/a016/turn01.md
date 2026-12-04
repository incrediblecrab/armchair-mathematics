```lean
theorem simplex_gauge_xray_max {n : ℕ} (F : (Fin n → ℝ) →ₗ[ℝ] Space)
    (H : (Fin n → ℝ) → ℝ) (hmono : Monotone H)
    (hhom : ∀ (s : ℝ) (x : Fin n → ℝ), 0 ≤ s → H (s • x) = s * H x)
    (hpos : ∀ x : Fin n → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → 0 < H x)
    (a b : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ha₁ : (∑ i, a i) = 1) (hb₁ : (∑ i, b i) = 1)
    (hab : ∀ i, a i = 0 ∨ b i = 0) :
    let T : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1}
    let ray := fun p q : Fin n → ℝ =>
      ∫⁻ t in Icc (0 : ℝ) 1,
        ENNReal.ofReal (‖F (q - p)‖ / H ((1-t) • p + t • q))
    IsGreatest {w | ∃ p ∈ T, ∃ q ∈ T,
      (∃ s : ℝ, 0 ≤ s ∧ q - p = s • (b - a)) ∧ w = ray p q}
      (ray a b) := by
  intro T ray
  have haT : a ∈ T := ⟨ha, ha₁⟩
  have hbT : b ∈ T := ⟨hb, hb₁⟩
  have mix {p q : Fin n → ℝ} (hp : p ∈ T) (hq : q ∈ T)
      {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1-t) • p + t • q ∈ T := by
    obtain ⟨hp₀, hp₁⟩ := hp
    obtain ⟨hq₀, hq₁⟩ := hq
    constructor
    · intro i
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hp₀ i))
        (mul_nonneg ht.1 (hq₀ i))
    · change (∑ i, ((1-t) * p i + t * q i)) = 1
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp₁, hq₁]
      ring
  constructor
  · exact ⟨a, haT, b, hbT, ⟨1, zero_le_one, by simp⟩, rfl⟩
  · rintro w ⟨p, hp, q, hq, ⟨s, hs, he⟩, rfl⟩
    have hd (i : Fin n) : q i - p i = s * (b i - a i) := congrFun he i
    -- Disjoint endpoint supports force the same nonnegative residual
    -- in both endpoints of every parallel chord.
    have hpa (i : Fin n) : s * a i ≤ p i := by
      rcases hab i with hi | hi
      · simpa only [hi, mul_zero] using (hp.1 i : 0 ≤ p i)
      · have hh := hd i
        rw [hi, zero_sub, mul_neg] at hh
        linarith only [hh, hq.1 i]
    have hqb (i : Fin n) : s * b i ≤ q i := by
      have hh := hd i
      rw [mul_sub] at hh
      linarith only [hh, hpa i]
    dsimp only [ray]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ))
      (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))] with t ht
    have hdom : s • ((1-t) • a + t • b) ≤ (1-t) • p + t • q := by
      intro i
      change s * ((1-t) * a i + t * b i) ≤ (1-t) * p i + t * q i
      calc
        _ = (1-t) * (s * a i) + t * (s * b i) := by ring
        _ ≤ _ := add_le_add
          (mul_le_mul_of_nonneg_left (hpa i) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (hqb i) ht.1)
    have hH := hmono hdom
    rw [hhom s _ hs] at hH
    have hx := mix hp hq ht
    have hy := mix haT hbT ht
    apply ENNReal.ofReal_le_ofReal
    rw [he, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs]
    apply (div_le_div_iff₀ (hpos _ hx.1 hx.2) (hpos _ hy.1 hy.2)).2
    calc
      _ = ‖F (b - a)‖ * (s * H ((1-t) • a + t • b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hH (norm_nonneg _)
```
