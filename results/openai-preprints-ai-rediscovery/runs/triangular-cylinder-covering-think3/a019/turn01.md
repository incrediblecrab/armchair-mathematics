```lean
open scoped ENNReal NNReal

private theorem facetPair_common_perp (a b : Space) :
    ∃ d : Space, d ≠ 0 ∧ inner ℝ a d = 0 ∧ inner ℝ b d = 0 := by
  let L : Space →ₗ[ℝ] ℝ × ℝ :=
    (innerSL ℝ a).toLinearMap.prod (innerSL ℝ b).toLinearMap
  by_contra h
  have hk : L.ker = ⊥ := by
    apply le_antisymm ?_ bot_le
    intro d hd
    rw [Submodule.mem_bot]
    by_contra hn
    have he : L d = 0 := hd
    exact h ⟨d, hn, congrArg Prod.fst he, congrArg Prod.snd he⟩
  have hr : Module.finrank ℝ L.range ≤ 2 := by
    calc
      _ ≤ Module.finrank ℝ (ℝ × ℝ) := Submodule.finrank_le _
      _ = 2 := by norm_num [Module.finrank_prod]
  have he : Module.finrank ℝ L.range = 3 := by
    simpa [hk, Space] using L.finrank_range_add_finrank_ker
  omega

private theorem facetPair_abs_cancel (x y : ℝ) (h : |y| ≤ |x|) :
    |x + y| + |x + -y| = |x| + |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h ⊢
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [abs_of_nonneg (show 0 ≤ x + y by linarith),
      abs_of_nonneg (show 0 ≤ x + -y by linarith)]
    ring
  · rw [abs_of_nonpos hx] at h ⊢
    obtain ⟨hl, hr⟩ := abs_le.mp h
    rw [abs_of_nonpos (show x + y ≤ 0 by linarith),
      abs_of_nonpos (show x + -y ≤ 0 by linarith)]
    ring

private theorem facetPair_min_rigid {N : ℕ} (n : Fin N → Space) (u : Space)
    (hu : ‖u‖ = 1) (hp : 0 < ∑ i, |inner ℝ (n i) u|)
    (hm : ∀ v : Space, ‖v‖ = 1 →
      ∑ i, |inner ℝ (n i) u| ≤ ∑ i, |inner ℝ (n i) v|)
    (d : Space) (hud : inner ℝ u d = 0)
    (hk : ∀ i, inner ℝ (n i) u = 0 → inner ℝ (n i) d = 0) : d = 0 := by
  classical
  by_contra hd
  let F (v : Space) : ℝ := ∑ i, |inner ℝ (n i) v|
  change 0 < F u at hp
  have hinc (v : Space) (hv : 1 < ‖v‖) : F u < F v := by
    have hv₀ := zero_lt_one.trans hv
    have hv₁ : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv₀),
        inv_mul_cancel₀ hv₀.ne']
    have hs : F (‖v‖⁻¹ • v) = ‖v‖⁻¹ * F v := by
      simp only [F, real_inner_smul_right, abs_mul, abs_of_pos (inv_pos.mpr hv₀),
        Finset.mul_sum]
    have H : F u ≤ F (‖v‖⁻¹ • v) := hm _ hv₁
    rw [hs] at H
    have H' : F u ≤ F v / ‖v‖ := by simpa only [div_eq_mul_inv, mul_comm] using H
    calc
      F u = F u * 1 := (mul_one _).symm
      _ < F u * ‖v‖ := mul_lt_mul_of_pos_left hv hp
      _ ≤ F v := (le_div_iff₀ hv₀).mp H'
  let s : ℝ := ∑ i, |inner ℝ (n i) d / inner ℝ (n i) u|
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  let t : ℝ := 1 / (1 + s)
  have hden : 0 < 1 + s := by linarith
  have ht : 0 < t := one_div_pos.mpr hden
  have hsmall (i : Fin N) : |t * inner ℝ (n i) d| ≤ |inner ℝ (n i) u| := by
    by_cases hz : inner ℝ (n i) u = 0
    · simp [hz, hk i hz]
    · have H : |inner ℝ (n i) d / inner ℝ (n i) u| ≤ s :=
        Finset.single_le_sum (fun j _ => abs_nonneg (inner ℝ (n j) d / inner ℝ (n j) u))
          (Finset.mem_univ i)
      rw [abs_div, div_le_iff₀ (abs_pos.mpr hz)] at H
      calc
        _ = |inner ℝ (n i) d| / (1 + s) := by
          rw [abs_mul, abs_of_pos ht]
          dsimp only [t]
          ring
        _ ≤ _ := (div_le_iff₀ hden).mpr (by nlinarith only [H, abs_nonneg (inner ℝ (n i) u)])
  have hcancel : F (u + t • d) + F (u + (-t) • d) = F u + F u := by
    dsimp only [F]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [inner_add_right, real_inner_smul_right, neg_mul]
    exact facetPair_abs_cancel _ _ (hsmall i)
  have hnorm (r : ℝ) (hr : r ≠ 0) : 1 < ‖u + r • d‖ := by
    by_contra! hh
    have H := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [norm_add_sq_real, real_inner_smul_right, hud, hu] at H
    have hn : 0 < ‖r • d‖ := norm_pos_iff.mpr (smul_ne_zero hr hd)
    nlinarith only [H, pow_pos hn 2]
  linarith only [hcancel, hinc _ (hnorm t ht.ne'), hinc _ (hnorm (-t) (neg_ne_zero.mpr ht.ne'))]

/-- A strict-deficit certificate using compact clusters (not necessarily convex).
The price test for a polyhedral brightness minorant needs only the two unit
directions perpendicular to each nonparallel pair of its normals. -/
theorem facetPair_cluster_counterexample
    {K : Set Space} (hK : IsConvexBody K) {m N : ℕ}
    (G : Fin m → Set Space) (hG : ∀ i, IsCompact (G i))
    (hmesh : ∀ x ∈ K, ∃ i, x ∈ G i)
    (axis : Fin m → Space) (haxis : ∀ i, ‖axis i‖ = 1)
    (b : Fin m → ℝ≥0)
    (hprice : ∀ i, Measure.euclideanHausdorffMeasure 2 (projection (axis i) '' G i) ≤
      (b i : ℝ≥0∞))
    (n : Fin N → Space)
    (hpair : ∃ i j, n i ≠ 0 ∧ ¬ ∃ r : ℝ, n j = r • n i)
    (hminor : ∀ u : Space, ‖u‖ = 1 → ∑ i, |inner ℝ (n i) u| ≤ shadowArea K u)
    (htest : ∀ i j, n i ≠ 0 → (¬ ∃ r : ℝ, n j = r • n i) →
      ∀ u : Space, ‖u‖ = 1 → inner ℝ (n i) u = 0 → inner ℝ (n j) u = 0 →
        2 * (∑ k, (b k : ℝ)) < ∑ k, |inner ℝ (n k) u|) : ¬ P := by
  classical
  let F (v : Space) : ℝ := ∑ k, |inner ℝ (n k) v|
  obtain ⟨i₀, j₀, hi₀, hij₀⟩ := hpair
  have hS : (Metric.sphere (0 : Space) 1).Nonempty := by
    have hp := norm_pos_iff.mpr hi₀
    refine ⟨‖n i₀‖⁻¹ • n i₀, ?_⟩
    simp only [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
  have hF : Continuous F := by unfold F; fun_prop
  obtain ⟨u, hus, hum⟩ :=
    (isCompact_sphere (0 : Space) 1).exists_isMinOn hS hF.continuousOn
  have hu : ‖u‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hus
  have hm (v : Space) (hv : ‖v‖ = 1) : F u ≤ F v := by
    have hv' : v ∈ Metric.sphere (0 : Space) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hv
    first | exact hum hv' | exact hum v hv' | exact hum.le hv'
  have hactive : ∃ i j, n i ≠ 0 ∧ (¬ ∃ r : ℝ, n j = r • n i) ∧
      inner ℝ (n i) u = 0 ∧ inner ℝ (n j) u = 0 := by
    by_cases hp : 0 < F u
    · by_contra hnone
      by_cases hex : ∃ i, inner ℝ (n i) u = 0 ∧ n i ≠ 0
      · obtain ⟨i, hi, hi'⟩ := hex
        obtain ⟨d, hd, hud, hid⟩ := facetPair_common_perp u (n i)
        apply hd (facetPair_min_rigid n u hu hp hm d hud ?_)
        intro j hj
        have hpar : ∃ r : ℝ, n j = r • n i := by
          by_contra hnot
          exact hnone ⟨i, j, hi', hnot, hi, hj⟩
        obtain ⟨r, hr⟩ := hpar
        simp [hr, real_inner_smul_left, hid]
      · obtain ⟨d, hd, hud, _⟩ := facetPair_common_perp u u
        apply hd (facetPair_min_rigid n u hu hp hm d hud ?_)
        intro i hi
        have hz : n i = 0 := by
          by_contra hn
          exact hex ⟨i, hi, hn⟩
        simp [hz]
    · have hz (i : Fin N) : inner ℝ (n i) u = 0 := by
        have hle : |inner ℝ (n i) u| ≤ F u :=
          Finset.single_le_sum (fun j _ => abs_nonneg (inner ℝ (n j) u)) (Finset.mem_univ i)
        exact abs_eq_zero.mp (le_antisymm (hle.trans (le_of_not_gt hp)) (abs_nonneg _))
      exact ⟨i₀, j₀, hi₀, hij₀, hz i₀, hz j₀⟩
  obtain ⟨i, j, hi, hij, hiu, hju⟩ := hactive
  have hstrict : 2 * (∑ k, (b k : ℝ)) < F u := htest i j hi hij u hu hiu hju
  have hlower : F u ≤ minShadowArea K := by
    unfold minShadowArea
    refine le_csInf ⟨shadowArea K u, u, hu, rfl⟩ ?_
    rintro a ⟨v, hv, rfl⟩
    exact (hm v hv).trans (hminor v hv)
  have hproj (k : Fin m) : Continuous (projection (axis k)) := by
    unfold projection
    fun_prop
  let c (k : Fin m) : Cylinder :=
    { axis := axis k
      base := projection (axis k) '' G k
      unit_axis := haxis k
      perpendicular := by
        rintro _ ⟨x, _, rfl⟩
        simp [projection, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq, haxis k]
      measurable := ((hG k).image (hproj k)).isClosed.measurableSet
      finite_area := ne_top_of_le_ne_top (by simp) (hprice k) }
  have hc : Covers K c := by
    intro x hx
    obtain ⟨k, hk⟩ := hmesh x hx
    refine ⟨k, ?_⟩
    rw [quarterGrid_carrier_eq_preimage]
    exact ⟨x, hk, rfl⟩
  have htotal : totalArea c ≤ ∑ k, (b k : ℝ) := by
    unfold totalArea
    apply Finset.sum_le_sum
    intro k _
    simpa only [c, area, ENNReal.coe_toReal] using
      ENNReal.toReal_mono (show (b k : ℝ≥0∞) ≠ ⊤ by simp) (hprice k)
  intro hP
  linarith only [hP K hK m c hc, hlower, htotal, hstrict]
```
