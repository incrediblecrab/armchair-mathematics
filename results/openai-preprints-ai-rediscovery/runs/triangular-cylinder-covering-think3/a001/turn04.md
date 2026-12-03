```lean
/-- For a positive facet brightness formula, the minimum is attained on the
common kernel of two independent facet forms. Thus each independent pair
contributes only two antipodal unit directions to the minimum-shadow test. -/
theorem minShadowArea_attained_on_facet_pair
    {K : Set Space} {m : ℕ} (a : Fin m → Space →L[ℝ] ℝ)
    (hfacet : ∀ v : Space, ‖v‖ = 1 → shadowArea K v = ∑ i, |a i v|)
    (hpos : ∀ v : Space, ‖v‖ = 1 → 0 < shadowArea K v)
    (v₀ : Space) (hv₀ : ‖v₀‖ = 1) :
    ∃ (u : Space) (i j : Fin m), ‖u‖ = 1 ∧
      a i u = 0 ∧ a j u = 0 ∧ a i ≠ 0 ∧
      (¬ ∃ c : ℝ, a j = c • a i) ∧ minShadowArea K = shadowArea K u := by
  classical
  let F : Space → ℝ := fun v => ∑ i, |a i v|
  have hcont : Continuous F := by
    dsimp only [F]
    fun_prop
  have hcompact : IsCompact {v : Space | ‖v‖ = 1} := by
    simpa only [Metric.sphere, dist_zero_right] using
      (isCompact_sphere (0 : Space) (1 : ℝ))
  obtain ⟨u, hu, hmin₀⟩ := hcompact.exists_isMinOn ⟨v₀, hv₀⟩ hcont.continuousOn
  have hu₁ : ‖u‖ = 1 := hu
  have hmin (v : Space) (hv : ‖v‖ = 1) : F u ≤ F v := by
    first
    | exact hmin₀ v hv
    | exact hmin₀ hv
    | exact hmin₀.le hv
    | exact (isMinOn_iff.mp hmin₀) v hv
  have hFu : 0 < F u := by
    change 0 < ∑ i, |a i u|
    rw [← hfacet u hu₁]
    exact hpos u hu₁
  have grow (v : Space) (hv : 1 < ‖v‖) : F u < F v := by
    have hp : 0 < ‖v‖ := zero_lt_one.trans hv
    have hn : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']
    have he : F (‖v‖⁻¹ • v) = F v / ‖v‖ := by
      rw [div_eq_mul_inv, mul_comm (F v)]
      simp only [F, map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
        Finset.mul_sum]
    have hh := (le_div_iff₀ hp).mp ((hmin _ hn).trans he.le)
    exact lt_of_lt_of_le (by nlinarith only [mul_pos hFu (sub_pos.mpr hv)]) hh
  have separate (w : Space) (horth : inner ℝ u w = 0)
      (hker : ∀ i, a i u = 0 → a i w = 0) : w = 0 := by
    by_contra hn
    let R (i : Fin m) := |a i w / a i u|
    let M := (∑ i, R i) + 1
    have hR (i : Fin m) : 0 ≤ R i := abs_nonneg _
    have hsR : 0 ≤ ∑ i, R i := Finset.sum_nonneg fun i _ => hR i
    have hM : 0 < M := by dsimp only [M]; linarith only [hsR]
    let t := M⁻¹
    have ht : 0 < t := inv_pos.mpr hM
    have hcancel : t * M = 1 := inv_mul_cancel₀ hM.ne'
    have small (i : Fin m) : |t * a i w| ≤ |a i u| := by
      by_cases hz : a i u = 0
      · simp [hz, hker i hz]
      have hi : R i ≤ ∑ j, R j :=
        Finset.single_le_sum (fun j _ => hR j) (Finset.mem_univ i)
      have hi' : R i ≤ M := hi.trans (by dsimp only [M]; linarith)
      change |a i w / a i u| ≤ M at hi'
      rw [abs_div] at hi'
      have hh := (div_le_iff₀ (abs_pos.mpr hz)).mp hi'
      calc
        |t * a i w| = t * |a i w| := by rw [abs_mul, abs_of_pos ht]
        _ ≤ t * (M * |a i u|) := mul_le_mul_of_nonneg_left hh ht.le
        _ = _ := by rw [← mul_assoc, hcancel, one_mul]
    have affine (b c : ℝ) (h : |c| ≤ |b|) :
        |b + c| + |b - c| = 2 * |b| := by
      rcases le_total 0 b with hb | hb
      · rw [abs_of_nonneg hb] at h ⊢
        obtain ⟨hl, hr⟩ := abs_le.mp h
        rw [abs_of_nonneg (by linarith : 0 ≤ b + c),
          abs_of_nonneg (by linarith : 0 ≤ b - c)]
        ring
      · rw [abs_of_nonpos hb] at h ⊢
        obtain ⟨hl, hr⟩ := abs_le.mp h
        rw [abs_of_nonpos (by linarith : b + c ≤ 0),
          abs_of_nonpos (by linarith : b - c ≤ 0)]
        ring
    have hsum : F (u + t • w) + F (u - t • w) = 2 * F u := by
      dsimp only [F]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simpa only [map_add, map_sub, map_smul, smul_eq_mul] using
        affine (a i u) (t * a i w) (small i)
    have htw : 0 < ‖t • w‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
      exact mul_pos ht (norm_pos_iff.mpr hn)
    have hdot : inner ℝ u (t • w) = 0 := by simp [real_inner_smul_right, horth]
    have longer (y : Space) (he : ‖y‖^2 = ‖u‖^2 + ‖t • w‖^2) : 1 < ‖y‖ := by
      by_contra! hy
      have hsq := pow_le_pow_left₀ (norm_nonneg y) hy 2
      rw [hu₁] at he
      nlinarith only [hsq, he, pow_pos htw 2]
    have hp := grow (u + t • w) (longer _ (by rw [norm_add_sq_real, hdot]; ring))
    have hm := grow (u - t • w) (longer _ (by rw [norm_sub_sq_real, hdot]; ring))
    linarith only [hp, hm, hsum]
  have kernel₂ (b : Space →L[ℝ] ℝ) :
      ∃ w : Space, w ≠ 0 ∧ inner ℝ u w = 0 ∧ b w = 0 := by
    let L : Space →ₗ[ℝ] ℝ × ℝ := (innerSL ℝ u).toLinearMap.prod b.toLinearMap
    have hni : ¬ Function.Injective L := by
      intro hinj
      have hd : Module.finrank ℝ Space ≤ Module.finrank ℝ (ℝ × ℝ) := by
        first
        | exact LinearMap.finrank_le_finrank_of_injective L hinj
        | exact LinearMap.finrank_le_finrank_of_injective hinj
        | exact?
      have hbad : (3 : ℕ) ≤ 2 := by
        first
        | simpa [Space, Module.finrank_prod] using hd
        | simpa [Space] using hd
      omega
    have hex : ∃ x y : Space, L x = L y ∧ x ≠ y := by
      by_contra h
      apply hni
      intro x y hxy
      by_contra hne
      exact h ⟨x, y, hxy, hne⟩
    obtain ⟨x, y, hxy, hne⟩ := hex
    have hz : L (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact ⟨x-y, sub_ne_zero.mpr hne, congrArg Prod.fst hz, congrArg Prod.snd hz⟩
  have hexi : ∃ i : Fin m, a i u = 0 ∧ a i ≠ 0 := by
    by_contra h
    obtain ⟨w, hw, hwu, _⟩ := kernel₂ 0
    apply hw
    apply separate w hwu
    intro i hi
    have hz : a i = 0 := by
      by_contra hn
      exact h ⟨i, hi, hn⟩
    simp [hz]
  obtain ⟨i, hi, hni⟩ := hexi
  have hexj : ∃ j : Fin m, a j u = 0 ∧ ¬ ∃ c : ℝ, a j = c • a i := by
    by_contra h
    obtain ⟨w, hw, hwu, hwi⟩ := kernel₂ (a i)
    apply hw
    apply separate w hwu
    intro j hj
    have hm : ∃ c : ℝ, a j = c • a i := by
      by_contra hn
      exact h ⟨j, hj, hn⟩
    obtain ⟨c, hc⟩ := hm
    simp [hc, hwi]
  obtain ⟨j, hj, hind⟩ := hexj
  refine ⟨u, i, j, hu₁, hi, hj, hni, hind, ?_⟩
  let S := {x : ℝ | ∃ v : Space, ‖v‖ = 1 ∧ x = shadowArea K v}
  have hmem : shadowArea K u ∈ S := ⟨u, hu₁, rfl⟩
  have hlo : ∀ x ∈ S, shadowArea K u ≤ x := by
    rintro x ⟨v, hv, rfl⟩
    rw [hfacet u hu₁, hfacet v hv]
    exact hmin v hv
  exact le_antisymm (csInf_le ⟨_, hlo⟩ hmem) (le_csInf ⟨_, hmem⟩ hlo)
```
