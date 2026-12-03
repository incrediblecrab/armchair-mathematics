```lean
private theorem triSep_clipped_ramp (d m w : ℝ)
    (hm : 0 < m) (hw : 0 ≤ w) (hend : d ≤ m*w) :
    (∫ x : ℝ in 0..w, max 0 (d-m*x)) = (max 0 d)^2/(2*m) := by
  by_cases hd : d ≤ 0
  · rw [max_eq_left hd]
    have H : (∫ x : ℝ in 0..w, max 0 (d-m*x)) = ∫ _ : ℝ in 0..w, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le hw] at hx
      exact max_eq_left (by linarith only [hd, mul_nonneg hm.le hx.1])
    rw [H]
    simp
  have hd' := lt_of_not_ge hd
  rw [max_eq_right hd'.le]
  let r := d/m
  have hr : 0 ≤ r := div_nonneg hd'.le hm.le
  have hrw : r ≤ w := (div_le_iff₀ hm).mpr (by linarith only [hend])
  have hmr : m*r = d := by dsimp [r]; field_simp
  have hc : Continuous (fun x : ℝ => max 0 (d-m*x)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (0 : ℝ) r) (hc.intervalIntegrable r w)]
  have HL : (∫ x : ℝ in 0..r, max 0 (d-m*x)) = ∫ x : ℝ in 0..r, d-m*x^1 := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hr] at hx
    change max 0 (d-m*x) = d-m*x^1
    rw [pow_one]
    exact max_eq_right (by linarith only [hmr,mul_le_mul_of_nonneg_left hx.2 hm.le])
  have HR : (∫ x : ℝ in r..w, max 0 (d-m*x)) = ∫ _ : ℝ in r..w, (0 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hrw] at hx
    exact max_eq_left (by linarith only [hmr,mul_le_mul_of_nonneg_left hx.1 hm.le])
  rw [HL, HR, intervalIntegral.integral_sub]
  · rw [intervalIntegral.integral_const_mul, integral_pow, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero, zero_pow (by decide : 2 ≠ 0),
      intervalIntegral.integral_zero, add_zero]
    dsimp [r]
    field_simp
    <;> ring
  · exact continuous_const.intervalIntegrable _ _
  · apply Continuous.intervalIntegrable
    fun_prop

theorem triSep_pencil_saving (k t : ℝ) (hk : 0 < k) (hk' : k < 1)
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    let d := 2*(1-2*t-k)/(1+k)^2
    let m := (1-k)/(k*(1+k)^2)
    let n := 4/((1-k)*(1+k)^2)
    (∫ x : ℝ in 0..2*k*(1-t), max 0 (d-m*x)) +
      (∫ x : ℝ in 0..(1-k)*(1-t), max 0 (d-n*x)) =
      (max 0 (1-2*t-k))^2/(2*(1-k)) := by
  intro d m n
  have h₀ : 0 < 1-k := sub_pos.mpr hk'
  have h₁ : 0 < 1+k := by linarith
  have h₂ : 0 ≤ 1-t := sub_nonneg.mpr ht'
  have hm : 0 < m := div_pos h₀ (by positivity)
  have hn : 0 < n := div_pos (by norm_num) (by positivity)
  have hL : d ≤ m*(2*k*(1-t)) := by
    dsimp only [d,m]
    field_simp [hk, h₁]
    nlinarith only [ht, mul_nonneg hk.le ht, mul_nonneg (sq_nonneg k) ht]
  have hR : d ≤ n*((1-k)*(1-t)) := by
    dsimp only [d,n]
    field_simp [h₀,h₁]
    nlinarith only [h₀,mul_pos h₀ h₁]
  rw [triSep_clipped_ramp d m _ hm (by positivity) hL,
    triSep_clipped_ramp d n _ hn (by positivity) hR]
  by_cases H : 0 ≤ 1-2*t-k
  · have hd : 0 ≤ d := div_nonneg (mul_nonneg (by norm_num) H) (sq_nonneg _)
    rw [max_eq_right H,max_eq_right hd]
    dsimp only [d,m,n]
    field_simp [hk.ne', h₀.ne', h₁.ne']
    <;> ring
  · have hd : d ≤ 0 := div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) (le_of_not_ge H)) (sq_nonneg _)
    rw [max_eq_left (le_of_not_ge H),max_eq_left hd]
    simp

theorem triSep_pencil_half (k t : ℝ) (hk : 0 ≤ k) (hk' : k < 1)
    (ht : 0 ≤ t) :
    1/2 ≤ t^2+(1-t)^2-(max 0 (1-2*t-k))^2/(2*(1-k)) := by
  by_cases h : 0 ≤ 1-2*t-k
  · rw [max_eq_right h]
    have h₀ : 0 ≤ 1-2*t := by linarith
    have H : 1-2*t-k ≤ (1-k)*(1-2*t) := by
      nlinarith only [mul_nonneg hk ht]
    have hh := mul_le_mul H (show 1-2*t-k ≤ 1-2*t by linarith)
      h (mul_nonneg (sub_nonneg.mpr hk'.le) h₀)
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by linarith)]
    nlinarith only [hh]
  · rw [max_eq_left (le_of_not_ge h)]
    simp only [zero_pow (by decide : 2 ≠ 0), zero_div, sub_zero]
    nlinarith only [sq_nonneg (1-2*t)]

theorem triSep_pencil_slice_floor (k u D R : ℝ) (hk : 0 ≤ k) :
    let M := max 1 k
    min D (2*R/(k+M)) ≤ (2*R + max 0 (u-k)*D)/(max u k + M) := by
  intro M
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hkM : 0 < k+M := add_pos_of_nonneg_of_pos hk hM
  let z := min D (2*R/(k+M))
  have hz : z*(k+M) ≤ 2*R := (le_div_iff₀ hkM).mp (min_le_right _ _)
  change z ≤ _
  rcases le_total u k with h | h
  · rw [max_eq_right h, max_eq_left (sub_nonpos.mpr h), zero_mul, add_zero]
    exact min_le_right _ _
  · rw [max_eq_left h, max_eq_right (sub_nonneg.mpr h)]
    apply (le_div_iff₀ (hkM.trans_le (add_le_add_left h M))).mpr
    have hD := mul_le_mul_of_nonneg_left (show z ≤ D from min_le_left _ _)
      (sub_nonneg.mpr h)
    nlinarith only [hD,hz]

theorem triSep_steep_pencil_no_saving (s k t l : ℝ) (hk : 1 ≤ k) (ht : 0 ≤ t) :
    min ((s-t)/k-l) (2*(s-k*l)/(k+max 1 k)) = (s-t)/k-l := by
  rw [max_eq_right hk]
  apply min_eq_left
  have hk' : 0 < k := by linarith
  have h : 2*(s-k*l)/(k+k) = s/k-l := by
    field_simp
    <;> ring
  rw [h]
  exact sub_le_sub_right (div_le_div_of_nonneg_right (by linarith) hk'.le) _
```
