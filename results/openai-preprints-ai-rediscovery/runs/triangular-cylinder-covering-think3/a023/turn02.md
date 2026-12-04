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
  have hd : Module.finrank ℝ Space ≤ Module.finrank ℝ (ℝ × ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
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
    have hne : u ≠ 0 := by rintro rfl; simp at hu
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
        simpa only [g, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] using hgw)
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

/-- Open patches of different outward-facing facets have disjoint shadows.
Thus individual patch prices give a brightness lower bound without computing
a projected polygon union, even if the patches omit all edges. -/
theorem rayTest_shadow_from_face_patches {K : Set Space} {n : ℕ}
    (F : Fin n → Set Space) (f : Fin n → Space →L[ℝ] ℝ) (d : Fin n → ℝ)
    (hsub : ∀ i, F i ⊆ K)
    (hon : ∀ i x, x ∈ F i → f i x = d i)
    (hbelow : ∀ i j, i ≠ j → ∀ x ∈ F j, f i x < d i)
    (u : Space) (hu : ‖u‖ = 1)
    (hfin : Measure.euclideanHausdorffMeasure 2 (projection u '' K) ≠ ⊤)
    (hm : ∀ i, MeasurableSet (projection u '' F i))
    (hpatch : ∀ i, |f i u| ≤ area (projection u '' F i)) :
    (∑ i, |f i u|) / 2 ≤ shadowArea K u := by
  classical
  let M : Measure Space := Measure.euclideanHausdorffMeasure 2
  have hside (s : ℝ) (hs : |s| = 1) :
      (∑ i, max (s * f i u) 0) ≤ shadowArea K u := by
    let B (i : Fin n) : Set Space :=
      if 0 < s * f i u then projection u '' F i else ∅
    have hB (i : Fin n) : B i ⊆ projection u '' K := by
      by_cases hi : 0 < s * f i u
      · simpa only [B, if_pos hi] using
          (Set.image_mono (hsub i) : projection u '' F i ⊆ projection u '' K)
      · simp [B, hi]
    have hBm (i : Fin n) : MeasurableSet (B i) := by
      by_cases hi : 0 < s * f i u <;> simp [B, hi, hm i]
    have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      by_cases hi : 0 < s * f i u
      · by_cases hj : 0 < s * f j u
        · simp only [B, if_pos hi, if_pos hj]
          apply Set.disjoint_left.mpr
          rintro z ⟨x, hx, ex⟩ ⟨y, hy, ey⟩
          let r := inner ℝ u x - inner ℝ u y
          have he : x - y = r • u := by
            calc
              _ = (projection u x - projection u y) + r • u := by
                dsimp only [projection, r]
                rw [sub_smul]
                abel
              _ = _ := by rw [ex.trans ey.symm, sub_self, zero_add]
          have hev (k : Fin n) : f k x - f k y = r * f k u := by
            rw [← map_sub, he, map_smul, smul_eq_mul]
          have ha : 0 < r * f i u := by
            rw [← hev i, hon i x hx]
            exact sub_pos.mpr (hbelow i j hij y hy)
          have hb : r * f j u < 0 := by
            rw [← hev j, hon j y hy]
            exact sub_neg.mpr (hbelow j i hij.symm x hx)
          nlinarith only [mul_pos ha hj, mul_neg_of_neg_of_pos hb hi]
        · simp [B, hj]
      · simp [B, hi]
    have hsum : M (⋃ i, B i) = ∑ i, M (B i) := by
      simpa only [tsum_fintype] using (measure_iUnion (μ := M) hd hBm)
    have hne (i : Fin n) : M (B i) ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (measure_mono (hB i))
    have hterm (i : Fin n) : max (s * f i u) 0 ≤ area (B i) := by
      by_cases hi : 0 < s * f i u
      · rw [max_eq_left hi.le]
        calc
          _ = |s * f i u| := (abs_of_pos hi).symm
          _ = |f i u| := by rw [abs_mul, hs, one_mul]
          _ ≤ _ := by simpa only [B, if_pos hi] using hpatch i
      · simp [B, hi, max_eq_right (le_of_not_gt hi), area]
    calc
      _ ≤ ∑ i, area (B i) := Finset.sum_le_sum fun i _ => hterm i
      _ = (ENNReal.ofReal (∑ i, area (B i))).toReal :=
        (ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg)).symm
      _ ≤ shadowArea K u := by
        apply ENNReal.toReal_mono hfin
        rw [ENNReal.ofReal_sum_of_nonneg]
        · calc
            _ = ∑ i, M (B i) :=
              Finset.sum_congr rfl fun i _ => ENNReal.ofReal_toReal (hne i)
            _ = M (⋃ i, B i) := hsum.symm
            _ ≤ _ := measure_mono (Set.iUnion_subset hB)
        · exact fun _ _ => ENNReal.toReal_nonneg
  have h := add_le_add (hside 1 (by norm_num)) (hside (-1) (by norm_num))
  rw [← Finset.sum_add_distrib] at h
  have hab (i : Fin n) :
      max (1 * f i u) 0 + max ((-1) * f i u) 0 = |f i u| := by
    rcases le_total (f i u) 0 with hi | hi
    · simp [max_eq_right hi, max_eq_left (neg_nonneg.mpr hi), abs_of_nonpos hi]
    · simp [max_eq_left hi, max_eq_right (neg_nonpos.mpr hi), abs_of_nonneg hi]
  simp_rw [hab] at h
  linarith only [h]
```
