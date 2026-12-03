```lean
open Metric

def firstDiskCenter : ℂ := ⟨1 / 2, 141347 / 10000⟩

def em16Rising (s : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, (s + (j : ℂ))

def em16Weight : ℕ → ℝ
  | 0 => 1 / (12 * 16)
  | 1 => -1 / (720 * 16^3)
  | 2 => 1 / (30240 * 16^5)
  | 3 => -1 / (1209600 * 16^7)
  | 4 => 1 / (47900160 * 16^9)
  | 5 => -691 / (1307674368000 * 16^11)
  | _ => 0

def em16Correction (s : ℂ) : ℂ :=
  ∑ k ∈ Finset.range 6, (em16Weight k : ℂ) * em16Rising s (2*k+1)

def em16Approx (s : ℂ) : ℂ :=
  (∑ j ∈ Finset.range 15, ((↑(j+1) : ℂ) ^ (-s))) +
    (16 : ℂ)^(-s) * (16 / (s - 1) + 1 / 2 + em16Correction s)

theorem em16_disk_factors {s : ℂ} (hs : s ∈ closedBall firstDiskCenter 1) :
    -(1 / 2 : ℝ) ≤ s.re ∧ 13 ≤ ‖s - 1‖ ∧
    (∀ n : ℕ, 1 ≤ n → n ≤ 16 → ‖(n : ℂ)^(-s)‖ ≤ 4) ∧
    ∀ m : ℕ, m ≤ 12 → ‖em16Rising s m‖ ≤ (27 : ℝ)^m := by
  have hsc := mem_closedBall.mp hs
  rw [dist_eq_norm] at hsc
  have hr := abs_le.mp ((Complex.abs_re_le_norm (s - firstDiskCenter)).trans hsc)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (s - firstDiskCenter)).trans hsc)
  change -1 ≤ s.re - 1/2 ∧ s.re - 1/2 ≤ 1 at hr
  change -1 ≤ s.im - 141347/10000 ∧ s.im - 141347/10000 ≤ 1 at hi
  have hcre : -(1 / 2 : ℝ) ≤ s.re := by linarith
  have hden : 13 ≤ ‖s - 1‖ := by
    have h := (le_abs_self ((s-1).im)).trans (Complex.abs_im_le_norm (s-1))
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h
    linarith
  refine ⟨hcre, hden, ?_, ?_⟩
  · intro n hn hn16
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : 0 < (n : ℝ) := by linarith
    have hcp : ‖((n : ℝ) : ℂ)^(-s)‖ = (n : ℝ)^(-s).re := by
      first
      | exact Complex.norm_cpow_eq_rpow_re_of_pos hn0 _
      | exact Complex.norm_cpow_eq_rpow_re_of_pos hn0
      | exact?
    calc
      ‖(n : ℂ)^(-s)‖ = (n : ℝ)^(-s).re := by simpa using hcp
      _ ≤ (n : ℝ)^(1/2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn' (by
        rw [Complex.neg_re]; linarith)
      _ ≤ (16 : ℝ)^(1/2 : ℝ) :=
        Real.rpow_le_rpow hn0.le (by exact_mod_cast hn16) (by norm_num)
      _ = 4 := by norm_num [← Real.sqrt_eq_rpow]
  · intro m hm
    have hcn : ‖firstDiskCenter‖ ≤ 15 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by norm_num [firstDiskCenter])
    have hsn : ‖s‖ ≤ 16 := by
      have h := norm_add_le (s - firstDiskCenter) firstDiskCenter
      rw [sub_add_cancel] at h
      linarith
    unfold em16Rising
    calc
      _ ≤ ∏ j ∈ Finset.range m, ‖s + (j : ℂ)‖ := by
        first
        | exact norm_prod_le _ _
        | simp [norm_prod]
      _ ≤ ∏ _j ∈ Finset.range m, (27 : ℝ) := by
        apply Finset.prod_le_prod (fun _ _ => norm_nonneg _)
        intro j hj
        have hjm := Finset.mem_range.mp hj
        have hj' : (j : ℝ) ≤ 11 := by exact_mod_cast (show j ≤ 11 by omega)
        have h := norm_add_le s (j : ℂ)
        rw [Complex.norm_natCast] at h
        linarith
      _ = _ := by simp

theorem em16_approx_disk_bound {s : ℂ} (hs : s ∈ closedBall firstDiskCenter 1) :
    ‖em16Approx s‖ ≤ 68 := by
  obtain ⟨_, hden, hpow, hrise⟩ := em16_disk_factors hs
  have hsum : ‖∑ j ∈ Finset.range 15, (↑(j+1) : ℂ)^(-s)‖ ≤ 60 := calc
    _ ≤ ∑ j ∈ Finset.range 15, ‖(↑(j+1) : ℂ)^(-s)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range 15, (4 : ℝ) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      exact hpow (j+1) (by omega) (by omega)
    _ = _ := by norm_num
  have hcorr : ‖em16Correction s‖ ≤ 1/4 := calc
    _ ≤ ∑ k ∈ Finset.range 6, ‖(em16Weight k : ℂ) * em16Rising s (2*k+1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range 6, |em16Weight k| * (27 : ℝ)^(2*k+1) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' := Finset.mem_range.mp hk
      simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs] using
        mul_le_mul_of_nonneg_left (hrise (2*k+1) (by omega)) (abs_nonneg (em16Weight k))
    _ ≤ _ := by norm_num [Finset.sum_range_succ, em16Weight]
  have hfrac : ‖(16 : ℂ) / (s - 1)‖ ≤ 5/4 := by
    rw [norm_div, div_le_iff₀ (show 0 < ‖s - 1‖ by linarith)]
    norm_num <;> linarith
  have hfct : ‖16 / (s - 1) + 1 / 2 + em16Correction s‖ ≤ 2 := by
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1/2 := by norm_num [norm_div]
    linarith only [norm_add_le (16 / (s-1)) (1/2 : ℂ),
      norm_add_le (16 / (s-1) + 1/2) (em16Correction s), hhalf, hfrac, hcorr]
  unfold em16Approx
  calc
    _ ≤ _ := norm_add_le _ _
    _ ≤ 60 + 4*2 := by
      rw [norm_mul]
      exact add_le_add hsum (mul_le_mul (hpow 16 (by decide) (by decide)) hfct
        (norm_nonneg _) (by norm_num))
    _ = _ := by norm_num

theorem em16_error_and_zeta_bound {s : ℂ} (hs : s ∈ closedBall firstDiskCenter 1)
    (hEM : ‖riemannZeta s - em16Approx s‖ ≤
      64 * (‖em16Rising s 12‖ * ‖(16 : ℂ)^(-s)‖) /
        ((96 : ℝ)^12 * (s.re + 11))) :
    ‖riemannZeta s - em16Approx s‖ ≤ 1/100000 ∧ ‖riemannZeta s‖ ≤ 70 := by
  obtain ⟨hx, _, hpow, hrise⟩ := em16_disk_factors hs
  have hp := mul_le_mul (hrise 12 (by decide)) (hpow 16 (by decide) (by decide))
    (norm_nonneg _) (show (0 : ℝ) ≤ 27^12 by positivity)
  have hpos : 0 < s.re + 11 := by linarith
  have herr : ‖riemannZeta s - em16Approx s‖ ≤ 1/100000 := by
    apply hEM.trans
    rw [div_le_iff₀ (by positivity)]
    linarith only [hp, hx]
  have h := norm_add_le (riemannZeta s - em16Approx s) (em16Approx s)
  rw [sub_add_cancel] at h
  exact ⟨herr, by linarith [em16_approx_disk_bound hs]⟩
```
