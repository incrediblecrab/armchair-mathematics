```lean
theorem cyclic_samples_enclose_taylor_jet {f : ℂ → ℂ} {c : ℂ}
    (hf : DiffContOnCl ℂ f (Metric.ball c 1))
    {M R ε : ℝ} (hM : ∀ w ∈ Metric.sphere c 1, ‖f w‖ ≤ M)
    (hR : 0 < R) (hR1 : R < 1) {K j : ℕ} (hj : j < K)
    (u : Circle) (hu : IsPrimitiveRoot (u : ℂ) K)
    (y : ℕ → ℂ)
    (hy : ∀ i < K, ‖y i - f (c + (R : ℂ) * (u : ℂ) ^ i)‖ ≤ ε) :
    ‖(K : ℂ)⁻¹ * (∑ i ∈ Finset.range K, (u : ℂ) ^ ((K - j) * i) * y i) -
      ((j.factorial : ℂ)⁻¹ * iteratedDeriv j f c) * (R : ℂ) ^ j‖ ≤
      ε + M * R ^ K / (1 - R) := by
  classical
  let A (k : ℕ) := (k.factorial : ℂ)⁻¹ * iteratedDeriv k f c
  let z (i : ℕ) := c + (R : ℂ) * (u : ℂ) ^ i
  let W (i : ℕ) := (u : ℂ) ^ ((K - j) * i)
  let t (i k : ℕ) := A k * ((R : ℂ) * (u : ℂ) ^ i) ^ k
  let T (i : ℕ) := ∑ k ∈ Finset.range K, t i k
  have hunit : ‖(u : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
  have hrad (i : ℕ) : ‖(R : ℂ) * (u : ℂ) ^ i‖ = R := by
    simp [norm_pow, hunit, Real.norm_eq_abs, abs_of_nonneg hR.le]
  have hsub (i : ℕ) : z i - c = (R : ℂ) * (u : ℂ) ^ i := by
    dsimp only [z]
    ring
  have hA (k : ℕ) : ‖A k‖ ≤ M := by
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
      (show (0 : ℝ) < 1 by norm_num) hf hM
    rw [show A k = iteratedDeriv k f c / (k.factorial : ℂ) by dsimp [A]; ring,
      norm_div, Complex.norm_natCast, div_le_iff₀ (show 0 < (k.factorial : ℝ) by positivity)]
    simpa [mul_comm] using H
  have ht (i k : ℕ) : ‖t i k‖ ≤ M * R ^ k := by
    simpa only [t, norm_mul, norm_pow, hunit, one_pow, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hR.le] using
      (mul_le_mul_of_nonneg_right (hA k) (pow_nonneg hR.le k))
  have herr (i : ℕ) (hi : i < K) : ‖y i - T i‖ ≤ ε + M * R ^ K / (1 - R) := by
    have hz : z i ∈ Metric.ball c 1 := by
      rwa [Metric.mem_ball, dist_eq_norm, hsub, hrad]
    have hall : (∑' k, A k * (z i - c) ^ k) = f (z i) :=
      Complex.taylorSeries_eq_on_ball' hz hf.differentiableOn
    rw [hsub] at hall
    change (∑' k, t i k) = f (z i) at hall
    have hg := hasSum_geometric_of_lt_one hR.le hR1
    have hs := Summable.of_nonneg_of_le (fun k => norm_nonneg (t i k)) (ht i)
      (hg.mul_left M).summable
    have hshift (k : ℕ) : ‖t i (k + K)‖ ≤ (M * R ^ K) * R ^ k :=
      (ht i (k + K)).trans_eq (by rw [pow_add]; ring)
    have hgK := hg.mul_left (M * R ^ K)
    have hsK := Summable.of_nonneg_of_le (fun k => norm_nonneg (t i (k + K)))
      hshift hgK.summable
    have he := hs.of_norm.sum_add_tsum_nat_add K
    rw [hall] at he
    have hrem : f (z i) - T i = ∑' k, t i (k + K) := by
      dsimp only [T]
      linear_combination -he
    have htail : ‖f (z i) - T i‖ ≤ M * R ^ K / (1 - R) := calc
      _ = ‖∑' k, t i (k + K)‖ := congrArg (fun a : ℂ => ‖a‖) hrem
      _ ≤ ∑' k, ‖t i (k + K)‖ := norm_tsum_le_tsum_norm hsK
      _ ≤ ∑' k, (M * R ^ K) * R ^ k := hsK.tsum_le_tsum hshift hgK.summable
      _ = _ := by rw [hgK.tsum_eq, div_eq_mul_inv]
    exact (show ‖y i - T i‖ ≤ ‖y i - f (z i)‖ + ‖f (z i) - T i‖ by
      simpa only [dist_eq_norm] using dist_triangle (y i) (f (z i)) (T i)).trans
        (add_le_add (hy i hi) htail)
  have hsmall (n : ℕ) (hn : 0 < n) (hnK : n < K) : (u : ℂ) ^ n ≠ 1 := by
    intro he
    have hd : K ∣ n := hu.dvd_of_pow_eq_one n he
    exact (not_le_of_gt hnK) (Nat.le_of_dvd hn hd)
  have horth (k : ℕ) (hk : k < K) :
      (∑ i ∈ Finset.range K, ((u : ℂ) ^ (K - j + k)) ^ i) =
        if k = j then (K : ℂ) else 0 := by
    by_cases he : k = j
    · subst k
      simp [Nat.sub_add_cancel hj.le, hu.pow_eq_one]
    rw [if_neg he]
    have hn : (u : ℂ) ^ (K - j + k) ≠ 1 := by
      by_cases hkj : k < j
      · exact hsmall _ (by omega) (by omega)
      · rw [show K - j + k = K + (k - j) by omega, pow_add, hu.pow_eq_one, one_mul]
        exact hsmall _ (by omega) (by omega)
    have hp : ((u : ℂ) ^ (K - j + k)) ^ K = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hu.pow_eq_one, one_pow]
    have H := geom_sum_mul ((u : ℂ) ^ (K - j + k)) K
    rw [hp, sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hn)
  have hfactor (i k : ℕ) :
      W i * t i k = (A k * (R : ℂ) ^ k) * ((u : ℂ) ^ (K - j + k)) ^ i := by
    have he : (u : ℂ) ^ ((K - j + k) * i) =
        (u : ℂ) ^ ((K - j) * i) * (u : ℂ) ^ (i * k) := by
      rw [Nat.add_mul, pow_add, Nat.mul_comm k i]
    dsimp only [W, t]
    simp only [mul_pow, ← pow_mul, he]
    ring
  have hsumT : (∑ i ∈ Finset.range K, W i * T i) = (A j * (R : ℂ) ^ j) * (K : ℂ) := calc
    _ = ∑ i ∈ Finset.range K, ∑ k ∈ Finset.range K, W i * t i k := by
      simp only [T, Finset.mul_sum]
    _ = ∑ k ∈ Finset.range K, ∑ i ∈ Finset.range K, W i * t i k := Finset.sum_comm
    _ = ∑ k ∈ Finset.range K, (A k * (R : ℂ) ^ k) * (if k = j then (K : ℂ) else 0) := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [← horth k (Finset.mem_range.mp hk), Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => hfactor i k)
    _ = _ := by simp [mul_ite, hj]
  have hK : 0 < K := Nat.zero_lt_of_lt hj
  have hKC : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hKR : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hscale : (K : ℂ)⁻¹ * (∑ i ∈ Finset.range K, W i * T i) = A j * (R : ℂ) ^ j := by
    rw [hsumT]
    field_simp [hKC] <;> ring
  have hb : ‖∑ i ∈ Finset.range K, W i * (y i - T i)‖ ≤
      (K : ℝ) * (ε + M * R ^ K / (1 - R)) := calc
    _ ≤ ∑ i ∈ Finset.range K, ‖W i * (y i - T i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.range K, (ε + M * R ^ K / (1 - R)) := by
      apply Finset.sum_le_sum
      intro i hi
      simpa only [W, norm_mul, norm_pow, hunit, one_pow, one_mul] using
        herr i (Finset.mem_range.mp hi)
    _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  change ‖(K : ℂ)⁻¹ * (∑ i ∈ Finset.range K, W i * y i) - A j * (R : ℂ) ^ j‖ ≤ _
  rw [← hscale, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  exact (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (Nat.cast_nonneg K))).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ hKR, one_mul])
```
