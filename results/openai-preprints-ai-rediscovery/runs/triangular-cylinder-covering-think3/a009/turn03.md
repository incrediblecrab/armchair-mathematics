```lean
theorem notP_of_finite_wall_kernel_prices
    {K : Set Space} (hK : IsConvexBody K)
    {m n : ℕ} (c : Fin m → Cylinder) (hc : Covers K c)
    (a : Fin n → Space →L[ℝ] ℝ) (probe : Finset (Fin n) → Space)
    (hprobe : ∀ (s : Finset (Fin n)) (x : Space), x ≠ 0 →
      (∀ i ∈ s, a i x = 0) →
      probe s ≠ 0 ∧ ∀ i ∈ s, a i (probe s) = 0)
    (hshadow : ∀ x : Space, ‖x‖ = 1 →
      (∑ i, |a i x|) ≤ shadowArea K x)
    (hprice : ∀ s, probe s ≠ 0 →
      (2 * totalArea c) * ‖probe s‖ < ∑ i, |a i (probe s)|) : ¬ P := by
  classical
  let B (x : Space) : ℝ := ∑ i, |a i x|
  have hcont : Continuous B := by
    dsimp [B]
    fun_prop
  have hhom (r : ℝ) (x : Space) : B (r • x) = |r| * B x := by
    simp [B, Finset.mul_sum, smul_eq_mul, abs_mul]
  obtain ⟨z, hz⟩ := hK.2.2
  obtain ⟨j, _⟩ := hc z (interior_subset hz)
  have hne : (Metric.sphere (0 : Space) 1).Nonempty :=
    ⟨(c j).axis, by simpa [Metric.mem_sphere] using (c j).unit_axis⟩
  obtain ⟨u, huS, hmin⟩ :=
    (isCompact_sphere (0 : Space) 1).exists_isMinOn hne hcont.continuousOn
  have hu : ‖u‖ = 1 := by simpa [Metric.mem_sphere] using huS
  have hu0 : u ≠ 0 := by
    rintro rfl
    simp at hu
  have hlo (x : Space) : B u * ‖x‖ ≤ B x := by
    by_cases hx : x = 0
    · simp [hx, B]
    have hn := norm_pos_iff.mpr hx
    have hN : ‖(‖x‖)⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
        inv_mul_cancel₀ hn.ne']
    have hS : (‖x‖)⁻¹ • x ∈ Metric.sphere (0 : Space) 1 := by
      simpa [Metric.mem_sphere] using hN
    have H : B u ≤ B ((‖x‖)⁻¹ • x) := by
      first | exact hmin _ hS | exact hmin hS | exact (isMinOn_iff.mp hmin) _ hS
    rw [hhom, abs_of_pos (inv_pos.mpr hn), mul_comm, ← div_eq_mul_inv] at H
    exact (le_div_iff₀ hn).mp H
  let s := Finset.univ.filter (fun i : Fin n => a i u = 0)
  obtain ⟨hp0, hp⟩ := hprobe s u hu0 (fun i hi => (Finset.mem_filter.mp hi).2)
  have hvan (i : Fin n) (hi : a i u = 0) : a i (probe s) = 0 :=
    hp i (by simp [s, hi])
  have hcost : (2 * totalArea c) * ‖probe s‖ < B (probe s) := hprice s hp0
  have harea : 0 ≤ totalArea c :=
    Finset.sum_nonneg fun i _ => ENNReal.toReal_nonneg
  have hbu : 0 < B u := by
    by_contra! H
    have hz' (i : Fin n) : a i u = 0 := by
      have H' : |a i u| ≤ B u :=
        Finset.single_le_sum (f := fun j : Fin n => |a j u|)
          (fun j _ => abs_nonneg _) (Finset.mem_univ i)
      exact abs_eq_zero.mp (le_antisymm (H'.trans H) (abs_nonneg _))
    have HB : B (probe s) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [hvan i (hz' i), abs_zero]
    rw [HB] at hcost
    exact (not_lt_of_ge (mul_nonneg (by linarith) (norm_nonneg _))) hcost
  have hline : ∃ r : ℝ, probe s = r • u := by
    let v := probe s - (inner ℝ u (probe s)) • u
    have huv : inner ℝ u v = 0 := by
      simp [v, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hu]
    have hvz (i : Fin n) (hi : a i u = 0) : a i v = 0 := by
      simp [v, hi, hvan i hi]
    by_contra hline'
    have hv : v ≠ 0 := fun he => hline' ⟨inner ℝ u (probe s), sub_eq_zero.mp he⟩
    -- At R • u, neither perturbation by v crosses a nonincident wall.
    let R : ℝ := 1 + ∑ i, |a i v| / |a i u|
    have hR : 0 < R := by dsimp [R]; positivity
    have hcap (i : Fin n) : |a i v| ≤ R * |a i u| := by
      by_cases hi : a i u = 0
      · simp [hi, hvz i hi]
      apply (div_le_iff₀ (abs_pos.mpr hi)).mp
      have H : |a i v| / |a i u| ≤ ∑ j : Fin n, |a j v| / |a j u| :=
        Finset.single_le_sum (f := fun j : Fin n => |a j v| / |a j u|)
          (fun j _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i)
      dsimp only [R]
      linarith
    have hterm (i : Fin n) :
        |a i (R • u + v)| + |a i (R • u - v)| = 2 * R * |a i u| := by
      simp only [map_add, map_sub, map_smul, smul_eq_mul]
      have H := hcap i
      rcases le_total 0 (a i u) with h | h
      · rw [abs_of_nonneg h] at H ⊢
        obtain ⟨hl, hr⟩ := abs_le.mp H
        rw [abs_of_nonneg (show 0 ≤ R * a i u + a i v by linarith),
          abs_of_nonneg (show 0 ≤ R * a i u - a i v by linarith)]
        ring
      · rw [abs_of_nonpos h] at H ⊢
        obtain ⟨hl, hr⟩ := abs_le.mp H
        rw [abs_of_nonpos (show R * a i u + a i v ≤ 0 by linarith),
          abs_of_nonpos (show R * a i u - a i v ≤ 0 by linarith)]
        ring
    have he : B (R • u + v) + B (R • u - v) = 2 * R * B u := by
      dsimp only [B]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => hterm i
    have hRu : ‖R • u‖ = R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR, hu, mul_one]
    have hort : inner ℝ (R • u) v = 0 := by simp [real_inner_smul_left, huv]
    have h₁ := norm_add_sq_real (R • u) v
    have h₂ := norm_sub_sq_real (R • u) v
    rw [hRu, hort] at h₁ h₂
    have hp' : R < ‖R • u + v‖ := by
      by_contra! H
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) H 2, h₁,
        pow_pos (norm_pos_iff.mpr hv) 2]
    have hm' : R < ‖R • u - v‖ := by
      by_contra! H
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) H 2, h₂,
        pow_pos (norm_pos_iff.mpr hv) 2]
    exact lt_irrefl (2 * R * B u) (calc
      2 * R * B u = B u * R + B u * R := by ring
      _ < B u * ‖R • u + v‖ + B u * ‖R • u - v‖ :=
        add_lt_add (mul_lt_mul_of_pos_left hp' hbu) (mul_lt_mul_of_pos_left hm' hbu)
      _ ≤ B (R • u + v) + B (R • u - v) := add_le_add (hlo _) (hlo _)
      _ = 2 * R * B u := he)
  obtain ⟨r, hr⟩ := hline
  rw [hr, hhom, norm_smul, Real.norm_eq_abs, hu, mul_one, mul_comm |r| (B u)] at hcost
  have hcheap : 2 * totalArea c < B u := by
    by_contra! H
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_right H (abs_nonneg r))) hcost
  have hB : B u ≤ minShadowArea K := by
    apply le_csInf
    · exact ⟨_, u, hu, rfl⟩
    · rintro b ⟨x, hx, rfl⟩
      have H : B u ≤ B x := by simpa only [hx, mul_one] using hlo x
      exact H.trans (hshadow x hx)
  intro hP
  linarith only [hP K hK m c hc, hcheap, hB]
```
