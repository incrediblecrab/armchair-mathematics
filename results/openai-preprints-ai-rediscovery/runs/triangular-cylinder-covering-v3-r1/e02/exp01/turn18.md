```lean
theorem cut_slice_trapezoid {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ConcaveOn ℝ (Icc a b) f) (hc : ContinuousOn f (Icc a b)) :
    (b-a)*(f a+f b)/2 ≤ ∫ t in a..b, f t := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let c := (b*f a-a*f b)/(b-a)
  let d := (f b-f a)/(b-a)
  have hi : IntervalIntegrable (fun t : ℝ => d*t) volume a b :=
    (show Continuous (fun t : ℝ => d*t) by fun_prop).intervalIntegrable _ _
  have hci : IntervalIntegrable (fun _ : ℝ => c) volume a b := intervalIntegrable_const
  have hle (t : ℝ) (ht : t ∈ Icc a b) : c+d*t ≤ f t := by
    let x := (b-t)/(b-a)
    let y := (t-a)/(b-a)
    have hd := sub_pos.mpr hlt
    have hxy : x+y=1 := by dsimp [x,y]; field_simp; ring
    have h := hf.2 (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
      (show b ∈ Icc a b from ⟨hab,le_rfl⟩)
      (div_nonneg (sub_nonneg.mpr ht.2) hd.le : 0 ≤ x)
      (div_nonneg (sub_nonneg.mpr ht.1) hd.le : 0 ≤ y) hxy
    simp only [smul_eq_mul] at h
    have he : x*a+y*b=t := by dsimp [x,y]; field_simp; ring
    rw [he] at h
    calc
      c+d*t = x*f a+y*f b := by dsimp [c,d,x,y]; ring
      _ ≤ f t := h
  have hmono := intervalIntegral.integral_mono_on hab (hci.add hi)
    (hc.intervalIntegrable_of_Icc hab) hle
  change (∫ t in a..b, c+d*t) ≤ ∫ t in a..b, f t at hmono
  rw [intervalIntegral.integral_add hci hi, intervalIntegral.integral_const,
    intervalIntegral.integral_const_mul, integral_id, smul_eq_mul] at hmono
  calc
    (b-a)*(f a+f b)/2 = (b-a)*c+d*((b^2-a^2)/2) := by
      dsimp [c,d]; field_simp; ring
    _ ≤ _ := hmono

theorem cut_slice_tent {f : ℝ → ℝ} {H t : ℝ} (ht : t ∈ Icc 0 H)
    (hf : ConcaveOn ℝ (Icc 0 H) f) (hc : ContinuousOn f (Icc 0 H))
    (h₀ : 0 ≤ f 0) (hH : 0 ≤ f H) :
    H*f t/2 ≤ ∫ z in 0..H, f z := by
  have sl : Icc 0 t ⊆ Icc 0 H := fun _ hz => ⟨hz.1,hz.2.trans ht.2⟩
  have sr : Icc t H ⊆ Icc 0 H := fun _ hz => ⟨ht.1.trans hz.1,hz.2⟩
  have hl := cut_slice_trapezoid ht.1 (hf.subset sl (convex_Icc ..)) (hc.mono sl)
  have hr := cut_slice_trapezoid ht.2 (hf.subset sr (convex_Icc ..)) (hc.mono sr)
  have he := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono sl).intervalIntegrable_of_Icc ht.1)
    ((hc.mono sr).intervalIntegrable_of_Icc ht.2)
  linarith only [hl,hr,he,mul_nonneg ht.1 h₀,mul_nonneg (sub_nonneg.mpr ht.2) hH]

-- Width f is normalized by the anchor parallelogram area / tetrahedron diameter.
-- hbox and htri are respectively the inscribed rhombus and the triangle at l.
theorem cut_benchmark_width_integral {f : ℝ → ℝ} {k l p q : ℝ}
    (hk : k ∈ Icc 0 l) (hl : l ≤ 1) (hp : p ≤ 1)
    (hshape : p+q ≤ 1+Real.sqrt 13/4 ∨
      q^2 ≤ (1-l) + l*(13/16) - l*(1-l)*(9/16))
    (hf : ConcaveOn ℝ (Icc 0 1) f) (hc : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ f t)
    (hbox : ∃ t ∈ Icc (0:ℝ) 1, 1 ≤ (p+q)*f t)
    (htri : l < 1 → 1-l ≤ (1-k)*f l) :
    1 ≤ 2*(1+Real.sqrt 13/4)*(∫ t in (0:ℝ)..1, f t) := by
  let R := 1+Real.sqrt 13/4
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have hs₀ := Real.sqrt_nonneg 13
  have halter : (l < 1 ∧ 1-k ≤ R*(1-l)) ∨ p+q ≤ R := by
    rcases hshape with h | hq
    · exact Or.inr h
    by_cases h : l ≤ 1/3
    · left
      have hh : 2 ≤ Real.sqrt 13 := by nlinarith only [hs,hs₀,sq_nonneg (Real.sqrt 13-2)]
      refine ⟨by linarith, ?_⟩
      dsimp [R]
      nlinarith only [hk.1,h,hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hl)]
    · right
      have hsq : q^2 ≤ (Real.sqrt 13/4)^2 := by
        nlinarith only [hs,hq,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hl)]
      have hle : q ≤ Real.sqrt 13/4 := by
        by_contra! hh
        nlinarith only [hsq,mul_pos (sub_pos.mpr hh)
          (show 0 < q+Real.sqrt 13/4 by linarith only [hs₀,hh])]
      dsimp [R]; linarith only [hle,hp]
  have hpeak : ∃ t ∈ Icc (0:ℝ) 1, 1 ≤ R*f t := by
    rcases halter with ⟨hlt,hb⟩ | hb
    · have hmem : l ∈ Icc (0:ℝ) 1 := ⟨hk.1.trans hk.2,hl⟩
      refine ⟨l,hmem,?_⟩
      by_contra! he
      nlinarith only [htri hlt,mul_le_mul_of_nonneg_right hb (hn l hmem),
        mul_pos (sub_pos.mpr hlt) (sub_pos.mpr he)]
    · obtain ⟨t,ht,he⟩ := hbox
      exact ⟨t,ht,he.trans (mul_le_mul_of_nonneg_right hb (hn t ht))⟩
  obtain ⟨t,ht,he⟩ := hpeak
  have htent := cut_slice_tent ht hf hc (hn 0 (by constructor <;> norm_num))
    (hn 1 (by constructor <;> norm_num))
  change 1 ≤ 2*R*_
  linarith only [he,mul_le_mul_of_nonneg_left htent hR]
```
