```lean
private theorem rayTest_common_null (f g : Space →ₗ[ℝ] ℝ) :
    ∃ w : Space, w ≠ 0 ∧ f w = 0 ∧ g w = 0 := by
  by_contra h
  have hinj : Function.Injective (f.prod g) := by
    intro x y he
    by_contra hxy
    apply h
    refine ⟨x - y, sub_ne_zero.mpr hxy, ?_, ?_⟩
    · exact (map_sub f x y).trans (sub_eq_zero.mpr (congrArg Prod.fst he))
    · exact (map_sub g x y).trans (sub_eq_zero.mpr (congrArg Prod.snd he))
  have hd : Module.finrank ℝ Space ≤ Module.finrank ℝ (ℝ × ℝ) := by
    first
    | exact LinearMap.finrank_le_finrank_of_injective (f.prod g) hinj
    | exact LinearMap.finrank_le_finrank_of_injective hinj
  norm_num [Space, Module.finrank_prod] at hd

private theorem rayTest_flat_window {n : ℕ} (a b : Fin n → ℝ)
    (hz : ∀ i, a i = 0 → b i = 0)
    (hdiff : (∑ i, (if a i < 0 then (-1 : ℝ) else 1) * b i) = 0) :
    ∃ t : ℝ, 0 < t ∧
      (∑ i, |a i + t * b i|) = ∑ i, |a i| ∧
      (∑ i, |a i - t * b i|) = ∑ i, |a i| := by
  classical
  let d := 1 + ∑ i, |b i| / |a i|
  have hd : 0 < d := by dsimp [d]; positivity
  let t := 1 / d
  have ht : 0 < t := one_div_pos.mpr hd
  have hb (i : Fin n) : t * |b i| ≤ |a i| := by
    by_cases hi : a i = 0
    · simp [hi, hz i hi]
    · have hs : |b i| / |a i| ≤ ∑ j, |b j| / |a j| :=
        Finset.single_le_sum (fun j _ => div_nonneg (abs_nonneg (b j)) (abs_nonneg (a j)))
          (Finset.mem_univ i)
      have h : |b i| / |a i| ≤ d := by dsimp [d]; linarith only [hs]
      have he := (div_le_iff₀ (abs_pos.mpr hi)).mp h
      calc
        t * |b i| = |b i| / d := by dsimp [t]; ring
        _ ≤ |a i| := (div_le_iff₀ hd).mpr (by simpa only [mul_comm d] using he)
  let σ (i : Fin n) : ℝ := if a i < 0 then -1 else 1
  have hterm (s : ℝ) (hs : |s| ≤ t) (i : Fin n) :
      |a i + s * b i| = |a i| + s * (σ i * b i) := by
    have hab : |s * b i| ≤ |a i| := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans (hb i)
    obtain ⟨hl, hh⟩ := abs_le.mp hab
    by_cases h : a i < 0
    · rw [abs_of_neg h] at hh
      rw [abs_of_nonpos (by linarith only [hh] : a i + s * b i ≤ 0), abs_of_neg h]
      simp only [σ, if_pos h]
      ring
    · have ha : 0 ≤ a i := le_of_not_gt h
      rw [abs_of_nonneg ha] at hl
      rw [abs_of_nonneg (by linarith only [hl] : 0 ≤ a i + s * b i), abs_of_nonneg ha]
      simp [σ, h]
  have hsum (s : ℝ) (hs : |s| ≤ t) :
      (∑ i, |a i + s * b i|) = ∑ i, |a i| := by
    simp_rw [hterm s hs]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      show (∑ i, σ i * b i) = 0 from hdiff, mul_zero, add_zero]
  refine ⟨t, ht, hsum t (by rw [abs_of_pos ht]), ?_⟩
  simpa only [neg_mul, sub_eq_add_neg] using
    hsum (-t) (by rw [abs_neg, abs_of_pos ht])

/-- For a proposed counterexample, a spanning sum-of-absolute-forms lower bound
on brightness needs a strict price check only on the common kernels of pairs of
independent forms. Each such kernel meets the unit sphere in just two points. -/
theorem refute_of_facet_pair_prices {K : Set Space} (hK : IsConvexBody K)
    {m : ℕ} {c : Fin m → Cylinder} (hc : Covers K c)
    {n : ℕ} (f : Fin n → Space →L[ℝ] ℝ)
    (hspan : ∀ x : Space, (∀ i, f i x = 0) → x = 0)
    (hshadow : ∀ x : Space, ‖x‖ = 1 → (∑ i, |f i x|) ≤ shadowArea K x)
    (hprice : ∀ i j : Fin n, (∃ w : Space, f i w ≠ 0) →
      (∃ v : Space, f i v = 0 ∧ f j v ≠ 0) →
      ∀ x : Space, ‖x‖ = 1 → f i x = 0 → f j x = 0 →
        2 * totalArea c < ∑ k, |f k x|) : ¬ P := by
  classical
  let H (x : Space) : ℝ := ∑ i, |f i x|
  have hcont : Continuous H := by unfold H; fun_prop
  obtain ⟨z, hz⟩ := hK.2.2
  obtain ⟨k, _⟩ := hc z (interior_subset hz)
  have hS : (Metric.sphere (0 : Space) 1).Nonempty :=
    ⟨(c k).axis, by simpa [Metric.mem_sphere] using (c k).unit_axis⟩
  obtain ⟨u, huS, hminS⟩ :=
    (isCompact_sphere (0 : Space) 1).exists_isMinOn hS hcont.continuousOn
  have hu : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huS
  have hmin (x : Space) (hx : ‖x‖ = 1) : H u ≤ H x := by
    have hxS : x ∈ Metric.sphere (0 : Space) 1 := by simpa [Metric.mem_sphere] using hx
    first | exact hminS hxS | exact hminS x hxS
  have hpos : 0 < H u := by
    have hne : u ≠ 0 := by rintro rfl; simpa using hu
    obtain ⟨i, hi⟩ : ∃ i, f i u ≠ 0 := by
      by_contra! h
      exact hne (hspan u h)
    exact (abs_pos.mpr hi).trans_le
      (Finset.single_le_sum (fun j _ => abs_nonneg (f j u)) (Finset.mem_univ i))
  have hscale (r : ℝ) (hr : 0 ≤ r) (x : Space) : H (r • x) = r * H x := by
    simp only [H, map_smul, smul_eq_mul, abs_mul, abs_of_nonneg hr, Finset.mul_sum]
  have hball (x : Space) (hx : H x = H u) : ‖x‖ ≤ 1 := by
    by_contra! hbig
    have hn : 0 < ‖x‖ := zero_lt_one.trans hbig
    have hy : ‖(1 / ‖x‖) • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hn),
        one_div, inv_mul_cancel₀ hn.ne']
    have hd : H u ≤ H u / ‖x‖ := by
      calc
        H u ≤ H ((1 / ‖x‖) • x) := hmin _ hy
        _ = H u / ‖x‖ := by rw [hscale _ (one_div_pos.mpr hn).le, hx]; ring
    nlinarith only [(le_div_iff₀ hn).mp hd, mul_pos hpos (sub_pos.mpr hbig)]
  let g : Space →ₗ[ℝ] ℝ :=
    ∑ i, (if f i u < 0 then (-1 : ℝ) else 1) • (f i).toLinearMap
  have active (w : Space) (hw : w ≠ 0) (hgw : g w = 0) :
      ∃ i, f i u = 0 ∧ f i w ≠ 0 := by
    by_contra h
    have hz' (i : Fin n) (hi : f i u = 0) : f i w = 0 := by
      by_contra hn
      exact h ⟨i, hi, hn⟩
    obtain ⟨t, ht, hp, hm⟩ := rayTest_flat_window
      (fun i => f i u) (fun i => f i w) hz' (by
        simpa [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hgw)
    have hp' : H (u + t • w) = H u := by
      simpa only [H, map_add, map_smul, smul_eq_mul] using hp
    have hm' : H (u - t • w) = H u := by
      simpa only [H, map_sub, map_smul, smul_eq_mul] using hm
    have hp₂ := pow_le_pow_left₀ (norm_nonneg _) (hball _ hp') 2
    have hm₂ := pow_le_pow_left₀ (norm_nonneg _) (hball _ hm') 2
    rw [norm_add_sq_real, hu] at hp₂
    rw [norm_sub_sq_real, hu] at hm₂
    have htw : 0 < ‖t • w‖ := norm_pos_iff.mpr (smul_ne_zero ht.ne' hw)
    nlinarith only [hp₂, hm₂, pow_pos htw 2]
  obtain ⟨w, hw, hgw, _⟩ := rayTest_common_null g g
  obtain ⟨i, hi, hiw⟩ := active w hw hgw
  obtain ⟨v, hv, hgv, hiv⟩ := rayTest_common_null g (f i).toLinearMap
  obtain ⟨j, hj, hjv⟩ := active v hv hgv
  have hstrict : 2 * totalArea c < H u :=
    hprice i j ⟨w, hiw⟩ ⟨v, hiv, hjv⟩ u hu hi hj
  have hlower : H u ≤ minShadowArea K := by
    unfold minShadowArea
    apply le_csInf
    · exact ⟨_, (c k).axis, (c k).unit_axis, rfl⟩
    · rintro a ⟨x, hx, rfl⟩
      exact (hmin x hx).trans (hshadow x hx)
  intro hP
  linarith only [hP K hK m c hc, hlower, hstrict]
```
