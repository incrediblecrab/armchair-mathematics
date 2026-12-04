```lean
#check Measure.addHaar_preimage_linearMap
#check Measure.addHaar_image_linearMap
#check Matrix.toLin'
#check LinearMap.det_toLin'
#check Matrix.det_toLin'
#check Matrix.det_fin_two
#check Matrix.toLin'_apply
#check MeasureTheory.volume_pi
#check Real.volume_Icc
#check MeasureTheory.volume_pi_Icc
#check MeasureTheory.Measure.pi_pi
#check MeasureTheory.measureReal_iUnion_fintype_le

theorem needle_harmonic_spread {m : ℕ} (p t : Fin m → ℝ) (h : ℝ)
    (ht : ∀ i, 0 < t i) (hp : ∑ i, p i = 1)
    (hh : h*(∑ i, p i / t i) = 1) :
    (∑ i, p i*(t i)^2) = h^2 + ∑ i, p i*(t i-h)^2*(1+2*h/t i) := by
  have term (i : Fin m) :
      p i*(t i-h)^2*(1+2*h/t i) =
        p i*(t i)^2 - (3*h^2)*p i + (2*h^3)*(p i/t i) := by
    field_simp [(ht i).ne'] <;> ring
  simp_rw [term]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, hp, mul_one]
  nlinarith only [congrArg (fun z : ℝ => (2*h^2)*z) hh]

theorem needle_price_requires_second_moment {m : ℕ}
    (p X : Fin m → ℝ) (u W : ℝ) (hu : 0 ≤ u) (hW : 0 < W)
    (hp : ∀ i, 0 ≤ p i) (hx : ∀ i, 0 ≤ X i) (hm : ∑ i, p i = 1)
    (hbad : W*(∑ i, p i / Real.sqrt (1+u*X i)) < 1/Real.sqrt (1+u/2)) :
    W^2*(1+u/2) < 1+u*(∑ i, p i*X i) := by
  by_contra! h
  let H := Real.sqrt (1+u/2)
  let t (i : Fin m) := Real.sqrt (1+u*X i)
  have hH : 0 < H := Real.sqrt_pos.mpr (by positivity)
  have hHsq : H^2 = 1+u/2 := Real.sq_sqrt (by positivity)
  have ht (i : Fin m) : 0 < t i := Real.sqrt_pos.mpr (by have := hx i; positivity)
  have htsq (i : Fin m) : (t i)^2 = 1+u*X i := Real.sq_sqrt (by have := hx i; positivity)
  have hst : ∑ i, p i*(t i)^2 = 1+u*(∑ i, p i*X i) := by
    simp_rw [htsq, mul_add, mul_one, show ∀ i, p i*(u*X i) = u*(p i*X i) by intro; ring]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hm]
  have hscale : 0 < W*H := mul_pos hW hH
  let l (i : Fin m) := t i / (W*H)
  have hs : ∑ i, p i*(l i)^2 ≤ 1 := by
    dsimp only [l]
    simp_rw [div_pow, ← mul_div_assoc]
    rw [← Finset.sum_div, div_le_one (sq_pos_of_pos hscale), hst, mul_pow, hHsq]
    exact h
  have hc := tileSweep_cost_of_second_moment p l hp (fun i => div_pos (ht i) hscale) hm hs
  have he (i : Fin m) : p i/l i = (p i/t i)*(W*H) := by
    dsimp only [l]
    field_simp [(ht i).ne', hscale.ne', hW.ne', hH.ne']
  simp_rw [he] at hc
  rw [← Finset.sum_mul] at hc
  change W*(∑ i, p i/t i) < 1/H at hbad
  nlinarith only [hc, (lt_div_iff₀ hH).mp hbad]

theorem needle_component_spread_barrier {m : ℕ}
    (p x y : Fin m → ℝ) (u W h k : ℝ)
    (hu : 0 ≤ u) (hW : 1 ≤ W) (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) (hh : 0 < h) (hk : 0 < k)
    (hex : h*(∑ i, p i/x i) = 1) (hey : k*(∑ i, p i/y i) = 1)
    (hsecx : 2 ≤ W*(∑ i, p i/x i)) (hsecy : 2 ≤ W*(∑ i, p i/y i))
    (hbad : W*(∑ i, p i/Real.sqrt (1+u*((x i)^2+(y i)^2))) < 1/Real.sqrt (1+u/2)) :
    W^2-1 < u * ((∑ i, p i*(x i-h)^2*(1+2*h/x i)) +
      (∑ i, p i*(y i-k)^2*(1+2*k/y i))) := by
  have hb := needle_price_requires_second_moment p (fun i => (x i)^2+(y i)^2)
    u W hu (lt_of_lt_of_le zero_lt_one hW) hp (fun i => by positivity) hm hbad
  have Hx : 2*h ≤ W := by
    nlinarith only [mul_le_mul_of_nonneg_left hsecx hh.le,
      congrArg (fun z : ℝ => W*z) hex]
  have Hy : 2*k ≤ W := by
    nlinarith only [mul_le_mul_of_nonneg_left hsecy hk.le,
      congrArg (fun z : ℝ => W*z) hey]
  have H : h^2+k^2 ≤ W^2/2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr Hx) (by linarith : 0 ≤ W+2*h),
      mul_nonneg (sub_nonneg.mpr Hy) (by linarith : 0 ≤ W+2*k)]
  simp_rw [mul_add] at hb
  rw [Finset.sum_add_distrib, needle_harmonic_spread p x h hx hm hex,
    needle_harmonic_spread p y k hy hm hey] at hb
  nlinarith only [hb, mul_le_mul_of_nonneg_left H hu]
```
