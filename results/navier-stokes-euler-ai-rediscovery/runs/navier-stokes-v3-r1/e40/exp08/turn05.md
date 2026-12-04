```lean
open MeasureTheory Set
open scoped ENNReal BigOperators

theorem cylinder_shell_parameters {δ H L : ℝ} (hδ : 0 < δ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1/2 ∧ ∀ T : ℝ, ∃ k : ℕ, 0 < k ∧
      H*s^3 + L*s^5 + T / 2^k ≤ δ*s^2/2 := by
  let s : ℝ := min (1/2) (δ / (4*(1+H+L)))
  have hs : 0 < s := lt_min (by norm_num) (by positivity)
  have hc : s ≤ 1/2 := min_le_left _ _
  have hx : s * (4*(1+H+L)) ≤ δ :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hs1 : s ≤ 1 := by linarith
  have h53 : s^5 ≤ s^3 := calc
    _ = (s^3*s)*s := by ring
    _ ≤ (s^3*1)*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by positivity)) hs1 hs.le (by positivity)
    _ = _ := by ring
  have hc' : (H+L)*s ≤ δ/4 := by linarith only [hx, hs]
  have hspace : H*s^3 + L*s^5 ≤ δ*s^2/4 := calc
    _ ≤ H*s^3 + L*s^3 := add_le_add le_rfl (mul_le_mul_of_nonneg_left h53 hL)
    _ = ((H+L)*s)*s^2 := by ring
    _ ≤ (δ/4)*s^2 := mul_le_mul_of_nonneg_right hc' (sq_nonneg _)
    _ = _ := by ring
  refine ⟨s, hs, hc, fun T => ?_⟩
  have hg : 0 < δ*s^2/4 := by positivity
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (T / (δ*s^2/4)) (by norm_num : (1:ℝ) < 2)
  have hn' := (div_lt_iff₀ hg).mp hn
  have hn1 : (2:ℝ)^n ≤ 2^(n+1) := by
    rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℝ)<2) n]
  have ht : T / 2^(n+1) ≤ δ*s^2/4 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [mul_comm (δ*s^2/4)]
    exact hn'.le.trans (mul_le_mul_of_nonneg_right hn1 hg.le)
  exact ⟨n+1, Nat.succ_pos _, by linarith only [hspace, ht]⟩

theorem cylinder_high_cubic_slice {N a b q d M S : ℝ}
    (hN : 0 ≤ N) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (hM : a ≤ M) (hS : 0 ≤ S)
    (hfreq : N^6 * a ≤ d) (hsob : b ≤ S^2 * d)
    (hinterp : q^2 ≤ a^3 * b^3) :
    N^3 * q ≤ M * S^3 * d^2 := by
  have hMs : a^2 ≤ M^2 := pow_le_pow_left₀ ha hM 2
  have hprod := mul_le_mul hMs hfreq (mul_nonneg (pow_nonneg hN _) ha) (sq_nonneg M)
  have hpow : b^3 ≤ (S^2*d)^3 := pow_le_pow_left₀ hb hsob 3
  have hsq : (N^3*q)^2 ≤ (M*S^3*d^2)^2 := calc
    _ = N^6 * q^2 := by ring
    _ ≤ N^6 * (a^3*b^3) := mul_le_mul_of_nonneg_left hinterp (pow_nonneg hN _)
    _ = (a^2 * (N^6*a)) * b^3 := by ring
    _ ≤ (M^2*d) * (S^2*d)^3 :=
      mul_le_mul hprod hpow (pow_nonneg hb _) (mul_nonneg (sq_nonneg _) hd)
    _ = _ := by ring
  have hm := ha.trans hM
  have hnon : 0 ≤ M*S^3*d^2 := by positivity
  exact le_of_not_gt fun h => (not_lt_of_ge hsq) (pow_lt_pow_left₀ h hnon (by decide : 2 ≠ 0))

theorem cylinder_high_cubic_energy {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {N M S : ℝ} (hN : 0 < N) (hS : 0 ≤ S)
    {a b d q : α → ℝ} (hq : AEStronglyMeasurable q μ)
    (hd : Integrable (fun t => d t ^ 2) μ)
    (h : ∀ᵐ t ∂μ, 0 ≤ a t ∧ 0 ≤ b t ∧ 0 ≤ d t ∧ 0 ≤ q t ∧ a t ≤ M ∧
       N^6 * a t ≤ d t ∧ b t ≤ S^2 * d t ∧ q t ^ 2 ≤ a t ^ 3 * b t ^ 3) :
    Integrable q μ ∧ (∫ t, q t ∂μ) ≤ (M*S^3 / N^3) * ∫ t, d t ^ 2 ∂μ := by
  let c := M*S^3 / N^3
  have hb : ∀ᵐ t ∂μ, q t ≤ c * d t ^ 2 := by
    filter_upwards [h] with t ht
    obtain ⟨ha,hb,hd,_,hM,hf,hs,hi⟩ := ht
    have hh := cylinder_high_cubic_slice hN.le ha hb hd hM hS hf hs hi
    have heq : c * d t ^ 2 = M*S^3*d t ^ 2 / N^3 := by dsimp [c]; ring
    rw [heq, le_div_iff₀ (pow_pos hN 3), mul_comm]
    exact hh
  have hdom := hd.const_mul c
  have hi : Integrable q μ := hdom.mono' hq (by
    filter_upwards [h, hb] with t ht hbt
    simpa only [Real.norm_eq_abs, abs_of_nonneg ht.2.2.2.1] using hbt)
  refine ⟨hi, (integral_mono_ae hi hdom hb).trans_eq ?_⟩
  exact integral_const_mul _ _

#check fderiv_smul
#check HasFDerivAt.smul
#check ContinuousLinearMap.opNorm_le_bound
#check ContinuousLinearMap.smulRight_apply
#check MeasureTheory.setIntegral_le_const
#check MeasureTheory.integral_prod
#check MeasureTheory.integral_prod_mul
#check Measure.addHaar_ball
#check MeasureTheory.Measure.addHaar_real_ball
#check Real.holderConjugate_iff
```
