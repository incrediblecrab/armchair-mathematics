```lean
namespace HalvingAction

theorem hit_cost {r u w : ℝ → ℝ} {T s g : ℝ} (n : ℕ) (hs : s ∈ Icc 0 T)
    (hr : ∀ t ∈ Icc 0 T, 0 < r t)
    (hu : ∀ t ∈ Icc 0 T, HasDerivAt r (u t) t)
    (cu : ContinuousOn u (Icc 0 T)) (cw : ContinuousOn w (Icc 0 T))
    (hw : ∀ t ∈ Icc 0 T, u t ^ 2 + (g / r t) ^ 2 ≤ w t)
    (hit : (2 : ℝ) ^ n * r s ≤ r 0) :
    2 * Real.log 2 * |g| * (n : ℝ) ≤ ∫ t in 0..T, w t := by
  have hp : uIcc 0 s ⊆ Icc 0 T := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc le_rfl hs.2
  have hq : uIcc s T ⊆ Icc 0 T := by
    rw [uIcc_of_le hs.2]
    exact Icc_subset_Icc hs.1 le_rfl
  have cr : ContinuousOn r (uIcc 0 s) :=
    fun t ht => (hu t (hp ht)).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun t => 2 * |g| * (-(u t / r t))) (uIcc 0 s) :=
    continuousOn_const.mul ((cu.mono hp).div cr (fun t ht => (hr t (hp ht)).ne')).neg
  have work : 2 * |g| * Real.log (r 0 / r s) ≤ ∫ t in 0..s, w t := by
    rw [← CircleCascade.compression_integral
      (fun t ht => hr t (hp ht)) (fun t ht => hu t (hp ht)) (cu.mono hp),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hs.1 hc.intervalIntegrable
      (cw.mono hp).intervalIntegrable
    intro t ht
    calc
      2 * |g| * (-(u t / r t)) ≤ u t ^ 2 + (|g| / r t) ^ 2 := by
        simp only [div_eq_mul_inv]
        nlinarith only [sq_nonneg (u t + |g| * (r t)⁻¹)]
      _ = u t ^ 2 + (g / r t) ^ 2 := by simp only [div_pow, sq_abs]
      _ ≤ w t := hw t ⟨ht.1, ht.2.trans hs.2⟩
  have hl := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ n)
    ((le_div_iff₀ (hr s hs)).2 hit)
  rw [Real.log_pow] at hl
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * |g| by positivity)
  have tail : 0 ≤ ∫ t in s..T, w t := by
    apply intervalIntegral.integral_nonneg hs.2
    intro t ht
    exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hw t ⟨hs.1.trans ht.1, ht.2⟩)
  have hadd : (∫ t in 0..s, w t) + (∫ t in s..T, w t) = ∫ t in 0..T, w t :=
    intervalIntegral.integral_add_adjacent_intervals
      (cw.mono hp).intervalIntegrable (cw.mono hq).intervalIntegrable
  linarith only [hm, work, tail, hadd]

def hits {A : Type*} (r : A → ℝ → ℝ) (T : ℝ) (j : ℕ) : Set A :=
  {a | ∃ s ∈ Icc 0 T, (2 : ℝ) ^ (j+1) * r a s ≤ r a 0}

theorem hits_closed {A : Type*} [TopologicalSpace A] {T : ℝ} {r : A → ℝ → ℝ}
    (hr : Continuous (fun z : A × (Icc 0 T) => r z.1 z.2))
    (hbase : Continuous (fun a => r a 0)) (j : ℕ) : IsClosed (hits r T j) := by
  have hp : IsClosedMap (Prod.fst : A × (Icc 0 T) → A) := isClosedMap_fst_of_compactSpace
  have hc : IsClosed {z : A × (Icc 0 T) | (2 : ℝ) ^ (j+1) * r z.1 z.2 ≤ r z.1 0} :=
    isClosed_le (continuous_const.mul hr) (hbase.comp continuous_fst)
  have he : hits r T j =
      Prod.fst '' {z : A × (Icc 0 T) | (2 : ℝ) ^ (j+1) * r z.1 z.2 ≤ r z.1 0} := by
    ext a
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(a, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨b,t⟩, h, rfl⟩
      exact ⟨t, t.property, h⟩
  rw [he]
  exact hp _ hc

theorem crossing_budget {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (H : ℕ → Set A) (q W : A → ENNReal)
    (hH : ∀ j, MeasurableSet (H j)) (hq : Measurable q)
    (hit : ∀ᵐ a ∂μ, ∀ j : ℕ, a ∈ H j → q a * (↑(j+1) : ENNReal) ≤ W a) :
    (∑' j, ∫⁻ a in H j, q a ∂μ) ≤ ∫⁻ a, W a ∂μ := by
  classical
  calc
    _ = ∑' j, ∫⁻ a, (H j).indicator q a ∂μ := by simp_rw [lintegral_indicator (hH _) q]
    _ = ∫⁻ a, ∑' j, (H j).indicator q a ∂μ :=
      (lintegral_tsum (fun j => (hq.indicator (hH j)).aemeasurable)).symm
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hit] with a ha
      apply ENNReal.tsum_le_of_sum_range_le
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
        by_cases hn : a ∈ H n
        · calc
            _ ≤ ∑ _j ∈ Finset.range (n+1), q a := by
              apply Finset.sum_le_sum
              intro j _
              by_cases hj : a ∈ H j <;> simp [hj]
            _ = q a * (↑(n+1) : ENNReal) := by simp [mul_comm]
            _ ≤ W a := ha n hn
        · simpa [Finset.sum_range_succ, hn] using ih

theorem strip_budget {A B : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [MeasurableSpace B] (μ : Measure A) [SFinite μ] (ν : Measure B)
    (X : A → ℝ → B) (k : B → ℝ → ℝ) (r u : A → ℝ → ℝ) (g : A → ℝ)
    {E T : ℝ} (hT : 0 ≤ T)
    (hg : Measurable g)
    (cr : Continuous (fun z : A × (Icc 0 T) => r z.1 z.2))
    (c₀ : Continuous (fun a => r a 0))
    (flow : ∀ t ∈ Ioc 0 T, MeasurePreserving (fun a => X a t) μ ν)
    (hk : ∀ t ∈ Ioc 0 T, Measurable (fun x => ENNReal.ofReal (k x t)))
    (hprod : AEMeasurable (fun z : A × ℝ => ENNReal.ofReal (k (X z.1 z.2) z.2))
      (μ.prod (volume.restrict (Ioc 0 T))))
    (energy : ∀ t ∈ Ioc 0 T, (∫⁻ x, ENNReal.ofReal (k x t) ∂ν) ≤ ENNReal.ofReal E)
    (paths : ∀ᵐ a ∂μ, g a ≠ 0 →
      (∀ t ∈ Icc 0 T, 0 < r a t) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt (r a) (u a t) t) ∧
      ContinuousOn (u a) (Icc 0 T) ∧ ContinuousOn (fun t => k (X a t) t) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, u a t ^ 2 + (g a / r a t) ^ 2 ≤ k (X a t) t) :
    (∑' j, ∫⁻ a in hits r T j, ENNReal.ofReal (2 * Real.log 2 * |g a|) ∂μ) ≤
      ENNReal.ofReal E * ENNReal.ofReal T := by
  calc
    _ ≤ ∫⁻ a, ∫⁻ t in Ioc 0 T, ENNReal.ofReal (k (X a t) t) ∂volume ∂μ := by
      apply crossing_budget μ (hits r T) _ _ (fun j => (hits_closed cr c₀ j).measurableSet)
      · fun_prop
      filter_upwards [paths] with a ha
      intro j hj
      by_cases hz : g a = 0
      · simp [hz]
      obtain ⟨hr, hu, cu, cw, hw⟩ := ha hz
      obtain ⟨s, hs, hh⟩ := hj
      have h := hit_cost (j+1) hs hr hu cu cw hw hh
      rw [intervalIntegral.integral_of_le hT] at h
      have hi : IntervalIntegrable (fun t => k (X a t) t) volume 0 T :=
        (show ContinuousOn (fun t => k (X a t) t) (uIcc 0 T) by
          rwa [uIcc_of_le hT]).intervalIntegrable
      have nn : 0 ≤ᵐ[volume.restrict (Ioc 0 T)] (fun t => k (X a t) t) := by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
        exact (add_nonneg (sq_nonneg _) (sq_nonneg _)).trans (hw t ⟨ht.1.le, ht.2⟩)
      rw [← ofReal_integral_eq_lintegral_ofReal hi.1 nn]
      have h' := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (by positivity)] at h'
      have hcast (n : ℕ) : ENNReal.ofReal (n : ℝ) = (n : ENNReal) := by
        induction n with
        | zero => simp
        | succ n ih =>
          simp only [Nat.cast_succ, ENNReal.ofReal_add (Nat.cast_nonneg n) zero_le_one,
            ENNReal.ofReal_one, ih]
      rw [hcast (j+1)] at h'
      exact h'
    _ = ∫⁻ t in Ioc 0 T, ∫⁻ a, ENNReal.ofReal (k (X a t) t) ∂μ :=
      lintegral_lintegral_swap (f := fun a t => ENNReal.ofReal (k (X a t) t)) hprod
    _ ≤ ∫⁻ _t in Ioc 0 T, ENNReal.ofReal E := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      rw [(flow t ht).lintegral_comp (hk t ht)]
      exact energy t ht
    _ = _ := by simp [Real.volume_Ioc]

end HalvingAction
```
