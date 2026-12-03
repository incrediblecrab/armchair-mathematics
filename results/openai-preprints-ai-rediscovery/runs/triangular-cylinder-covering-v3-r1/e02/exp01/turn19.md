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
  have he : (∫ z in 0..t, f z) + (∫ z in t..H, f z) = ∫ z in 0..H, f z :=
    intervalIntegral.integral_add_adjacent_intervals
      ((hc.mono sl).intervalIntegrable_of_Icc ht.1)
      ((hc.mono sr).intervalIntegrable_of_Icc ht.2)
  linarith only [hl,hr,he,mul_nonneg ht.1 h₀,mul_nonneg (sub_nonneg.mpr ht.2) hH]

theorem cut_shallow_truncation_certificate {k l τ : ℝ}
    (hk : 0 ≤ k) (hkl : k ≤ l) (hl : l ≤ 1)
    (hτ : τ ∈ Icc 0 (1/10 : ℝ)) :
    let H := 1 - τ*(1-l)
    let g := fun z : ℝ => Real.sqrt (1-z*(1-z))
    (l < 1 ∧ l ≤ 1-τ ∧ 1-k ≤ 2*H*(1-l)) ∨
    (∃ b : ℝ, 0 < b ∧ b ≤ k ∧ b ≤ 1-τ ∧ k*l ≤ 2*H*b^2) ∨
    (∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ A+B = 1 ∧ A*k+B*l ≤ 1-τ ∧
      A*g k = B*g l ∧ g k + g l ≤ 2*H) := by
  dsimp only
  set H := 1 - τ*(1-l)
  set g := fun z : ℝ => Real.sqrt (1-z*(1-z))
  have hl0 := hk.trans hkl
  have hk1 := hkl.trans hl
  have hH : 9/10 ≤ H := by
    dsimp [H]
    nlinarith only [hτ.2, mul_nonneg hτ.1 hl0]
  by_cases hs : l ≤ 2/5
  · left
    refine ⟨by linarith, by linarith only [hs,hτ.2], ?_⟩
    nlinarith only [hk, hs, hH, mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hl)]
  right
  by_cases hb : 2/3 ≤ k
  · left
    refine ⟨min k (1-τ), lt_min (by linarith) (by linarith only [hτ.2]),
      min_le_left _ _, min_le_right _ _, ?_⟩
    rcases le_total k (1-τ) with h | h
    · rw [min_eq_left h]
      have h1 := mul_le_mul_of_nonneg_left hl hk
      have h2 := mul_nonneg (sub_nonneg.mpr hb) hk
      nlinarith only [h1,h2,hk,mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg k)]
    · rw [min_eq_right h]
      have h1 : k*l ≤ 1 := (mul_le_mul_of_nonneg_left hl hk).trans (by simpa using hk1)
      have h2 : (9/10 : ℝ)^2 ≤ (1-τ)^2 := by
        apply pow_le_pow_left₀ (by norm_num)
        linarith only [hτ.2]
      nlinarith only [h1,h2,mul_nonneg (sub_nonneg.mpr hH) (sq_nonneg (1-τ))]
  right
  have hg (z : ℝ) (hz : z ∈ Icc 0 1) :
      1/2 ≤ g z ∧ g z ≤ 1 ∧ (g z)^2 = 1-z*(1-z) := by
    have hh : 0 ≤ 1-z*(1-z) := by nlinarith only [sq_nonneg (z-1/2)]
    have he : (g z)^2 = 1-z*(1-z) := Real.sq_sqrt hh
    have hn : 0 ≤ g z := Real.sqrt_nonneg _
    have hu : 1-z*(1-z) ≤ 1 := by linarith only [mul_nonneg hz.1 (sub_nonneg.mpr hz.2)]
    exact ⟨by nlinarith only [he, hn, sq_nonneg (z-1/2), sq_nonneg (g z-1/2)],
      Real.sqrt_le_one.mpr hu, he⟩
  obtain ⟨hka,hkb,hks⟩ := hg k ⟨hk,hk1⟩
  obtain ⟨hla,hlb,hls⟩ := hg l ⟨hl0,hl⟩
  have hd : 0 < g k + g l := by linarith
  let A := g l / (g k + g l)
  let B := g k / (g k + g l)
  have hA : 1/3 ≤ A := (le_div_iff₀ hd).mpr (by linarith only [hla,hkb])
  have hB : 0 ≤ B := div_nonneg (by linarith only [hka]) hd.le
  have hadd : A+B = 1 := by dsimp [A,B]; field_simp; ring
  refine ⟨A,B,by linarith,hB,hadd,?_,?_,?_⟩
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hk1),
      mul_nonneg hB (sub_nonneg.mpr hl), hadd, le_of_not_ge hb, hτ.2]
  · change g l / (g k + g l) * g k = g k / (g k + g l) * g l
    ring
  · have hgain : l*(1-l) ≤ 2*(1-g l) := by nlinarith only [hls,sq_nonneg (1-g l)]
    have hτl : 4*τ ≤ l := by linarith only [le_of_not_ge hs,hτ.2]
    change g k + g l ≤ 2*(1-τ*(1-l))
    nlinarith only [hgain, hkb, mul_nonneg (sub_nonneg.mpr hτl) (sub_nonneg.mpr hl)]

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

theorem cut_benchmark_exact_ratio :
    (1/144 : ℝ) / (2*(Real.sqrt 2/6+Real.sqrt 26/24)*Real.sqrt 2) =
      (4-Real.sqrt 13)/72 := by
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h13 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)
  have h26 : Real.sqrt 26 = Real.sqrt 2 * Real.sqrt 13 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  rw [h26, div_eq_iff (by positivity)]
  linear_combination ((4-Real.sqrt 13)*(4+Real.sqrt 13)/864)*(-h2) + h13/432
```
