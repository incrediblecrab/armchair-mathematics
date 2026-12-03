```lean
private theorem triSep_abs_chord (a b : ℝ) (h : |b| ≤ |a|) :
    |a + b| + |a - b| = 2 * |a| := by
  rcases le_or_gt 0 a with ha | ha
  · rw [abs_of_nonneg ha] at h ⊢
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [abs_of_nonneg (by linarith : 0 ≤ a + b),
      abs_of_nonneg (by linarith : 0 ≤ a - b)]
    ring
  · rw [abs_of_neg ha] at h ⊢
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [abs_of_nonpos (by linarith : a + b ≤ 0),
      abs_of_nonpos (by linarith : a - b ≤ 0)]
    ring

theorem triSep_brightness_extremal_kernel {n : ℕ}
    (F : Fin n → Space →ₗ[ℝ] ℝ) (x y : Space)
    (hx : ‖x‖ = 1) (hp : 0 < ∑ i, |F i x|)
    (hmin : ∀ v : Space, (∑ i, |F i x|) * ‖v‖ ≤ ∑ i, |F i v|)
    (hperp : inner ℝ x y = 0)
    (hactive : ∀ i, F i x = 0 → F i y = 0) : y = 0 := by
  classical
  by_contra hn
  let B : ℝ := 1 + ∑ i, |F i y / F i x|
  have hsum : 0 ≤ ∑ i, |F i y / F i x| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB : 0 < B := by dsimp [B]; linarith
  have hb (i : Fin n) : |F i y| ≤ B * |F i x| := by
    by_cases hz : F i x = 0
    · simp [hactive i hz, hz]
    have hi : |F i y / F i x| ≤ ∑ j, |F j y / F j x| :=
      Finset.single_le_sum (f := fun j => |F j y / F j x|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    calc
      |F i y| = |F i y / F i x| * |F i x| := by
        rw [← abs_mul, div_mul_cancel₀ _ hz]
      _ ≤ B * |F i x| := mul_le_mul_of_nonneg_right
        (by dsimp [B]; linarith only [hi]) (abs_nonneg _)
  have hev (i : Fin n) :
      |F i (B • x + y)| + |F i (B • x - y)| = (2 * B) * |F i x| := by
    simp only [map_add, map_sub, map_smul, smul_eq_mul]
    have h := hb i
    rw [← abs_of_pos hB, ← abs_mul] at h
    rw [triSep_abs_chord _ _ h, abs_mul, abs_of_pos hB]
    ring
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hev i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at H
  have hy : 0 < ‖y‖ ^ 2 := pow_pos (norm_pos_iff.mpr hn) 2
  have hnorm (z : Space) (hz : ‖z‖ ^ 2 = B ^ 2 + ‖y‖ ^ 2) : B < ‖z‖ := by
    by_contra! h
    have hh := pow_le_pow_left₀ (norm_nonneg z) h 2
    linarith only [hh, hy, hz]
  have hplus : B < ‖B • x + y‖ := by
    apply hnorm
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hB, hx,
      real_inner_smul_left, hperp]
    ring
  have hminus : B < ‖B • x - y‖ := by
    apply hnorm
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hB, hx,
      real_inner_smul_left, hperp]
    ring
  have h₁ := (mul_lt_mul_of_pos_left hplus hp).trans_le (hmin _)
  have h₂ := (mul_lt_mul_of_pos_left hminus hp).trans_le (hmin _)
  linarith only [H, h₁, h₂]

theorem triSep_minimizer_active_line {n : ℕ}
    (F : Fin n → Space →ₗ[ℝ] ℝ) (x : Space)
    (hx : ‖x‖ = 1) (hp : 0 < ∑ i, |F i x|)
    (hmin : ∀ v : Space, (∑ i, |F i x|) * ‖v‖ ≤ ∑ i, |F i v|) :
    {z : Space | ∀ i, F i x = 0 → F i z = 0} =
      Set.range (fun t : ℝ => t • x) := by
  ext z
  constructor
  · intro hz
    let t := inner ℝ x z
    have hperp : inner ℝ x (z - t • x) = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
      dsimp [t]
      ring
    have ha (i : Fin n) (hi : F i x = 0) : F i (z - t • x) = 0 := by
      simp [map_sub, map_smul, hi, hz i hi]
    have h := triSep_brightness_extremal_kernel F x _ hx hp hmin hperp ha
    exact ⟨t, (sub_eq_zero.mp h).symm⟩
  · rintro ⟨t, rfl⟩ i hi
    simp [map_smul, hi]
```
