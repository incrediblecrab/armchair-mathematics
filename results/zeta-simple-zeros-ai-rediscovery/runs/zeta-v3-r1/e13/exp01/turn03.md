```lean
namespace MollifierDiagonal

open Filter Topology

theorem product_control {ι : Type*} (f : ι → ℂ) (g : ι → ℝ) {B : ℝ}
    (hg : HasSum g B) (hg₀ : ∀ i, 0 ≤ g i)
    (herr : ∀ s : Finset ι, ‖(∏ i ∈ s, f i) - 1‖ ≤ Real.exp (∑ i ∈ s, g i) - 1) :
    HasProd f (∏' i, f i) ∧ ‖(∏' i, f i) - 1‖ ≤ Real.exp B - 1 ∧
      ∀ s : Finset ι, ‖(∏' i, f i) - ∏ i ∈ s, f i‖ ≤
        (Real.exp (B - ∑ i ∈ s, g i) - 1) * Real.exp B := by
  classical
  let P := fun s : Finset ι => ∏ i ∈ s, f i
  let G := fun s : Finset ι => ∑ i ∈ s, g i
  let E := fun s : Finset ι => (Real.exp (B - G s) - 1) * Real.exp B
  have hsum (s : Finset ι) : G s ≤ B := by
    rw [← hg.tsum_eq]
    exact hg.summable.sum_le_tsum s (fun i _ => hg₀ i)
  have hbound (s : Finset ι) : ‖P s - 1‖ ≤ Real.exp B - 1 :=
    (herr s).trans (sub_le_sub_right (Real.exp_le_exp.mpr (hsum s)) 1)
  have hnorm (s : Finset ι) : ‖P s‖ ≤ Real.exp B := by
    have h := norm_add_le (P s - 1) (1 : ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith [hbound s]
  have hinc (s t : Finset ι) (hst : s ⊆ t) : dist (P t) (P s) ≤ E s := by
    have hs : G (t \ s) + G s = G t := Finset.sum_sdiff hst
    have hd : G (t \ s) ≤ B - G s := by linarith [hsum t]
    have he : ‖P (t \ s) - 1‖ ≤ Real.exp (B - G s) - 1 :=
      (herr _).trans (sub_le_sub_right (Real.exp_le_exp.mpr hd) 1)
    calc
      dist (P t) (P s) = ‖(P (t \ s) - 1) * P s‖ := by
        rw [dist_eq_norm, sub_one_mul, show P (t \ s) * P s = P t from Finset.prod_sdiff hst]
      _ = ‖P (t \ s) - 1‖ * ‖P s‖ := norm_mul _ _
      _ ≤ E s := mul_le_mul he (hnorm s) (norm_nonneg _) ((norm_nonneg _).trans he)
  have hG : Tendsto G atTop (𝓝 B) := hg
  have hsub : Tendsto (fun s => B - G s) atTop (𝓝 (B - B)) :=
    tendsto_const_nhds.sub hG
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa [E, Function.comp_def] using
      ((((Real.continuous_exp.tendsto _).comp hsub).sub_const 1).mul_const (Real.exp B)
  have hc : CauchySeq P := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    have hsmall : ∀ᶠ s in atTop, E s < ε / 2 :=
      hE.eventually (gt_mem_nhds (half_pos hε))
    obtain ⟨s, hs⟩ := eventually_atTop.mp hsmall
    refine ⟨s, fun m hm n hn => ?_⟩
    calc
      dist (P m) (P n) ≤ dist (P m) (P s) + dist (P n) (P s) := by
        rw [dist_comm (P n) (P s)]
        exact dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add ((hinc s m hm).trans_lt (hs s le_rfl))
        ((hinc s n hn).trans_lt (hs s le_rfl))
      _ = ε := add_halves _
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hc
  have hm : Multipliable f := ⟨a, ha⟩
  have ht : Tendsto P atTop (𝓝 (∏' i, f i)) := hm.hasProd
  refine ⟨hm.hasProd, le_of_tendsto ((ht.sub_const 1).norm) (Eventually.of_forall hbound), ?_⟩
  intro s
  apply le_of_tendsto ((ht.sub_const (P s)).norm)
  filter_upwards [eventually_ge_atTop s] with t hst
  simpa only [dist_eq_norm] using hinc s t hst

theorem exp_mul_error {δ B : ℝ} (hδ : 0 ≤ δ) (h₁ : δ ≤ 1) (hB : 0 ≤ B) :
    Real.exp (δ * B) - 1 ≤ δ * (B * Real.exp B) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(δ * B)))
    (Real.exp_pos (δ * B)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h
  have hδB : δ * B ≤ B := by simpa using mul_le_mul_of_nonneg_right h₁ hB
  calc
    _ ≤ (δ * B) * Real.exp (δ * B) := by nlinarith only [h]
    _ ≤ (δ * B) * Real.exp B :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hδB) (mul_nonneg hδ hB)
    _ = _ := mul_assoc _ _ _

theorem bilinear_product {ι : Type*} (f : ι → ℂ) (g : ι → ℝ) {δ B : ℝ}
    (hg : HasSum g B) (hg₀ : ∀ i, 0 ≤ g i) (hδ : 0 ≤ δ) (h₁ : δ ≤ 1)
    (hcut : ∀ s : Finset ι, ‖(∏ i ∈ s, f i) - 1‖ ≤
      Real.exp (∑ i ∈ s, δ * g i) - 1) :
    HasProd f (∏' i, f i) ∧ ‖(∏' i, f i) - 1‖ ≤ δ * (B * Real.exp B) := by
  obtain ⟨hp, hb, _⟩ := product_control f (fun i => δ * g i) (hg.mul_left δ)
    (fun i => mul_nonneg hδ (hg₀ i)) hcut
  have hB : 0 ≤ B := by rw [← hg.tsum_eq]; exact tsum_nonneg hg₀
  exact ⟨hp, hb.trans (exp_mul_error hδ h₁ hB)⟩

end MollifierDiagonal
```
