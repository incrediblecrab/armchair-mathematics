```lean
namespace MeshCertificate

open scoped ENNReal

theorem weighted_overlap {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    (μ : Measure α) (B : Set α) (A : ι → Set α) (hA : ∀ i, MeasurableSet (A i))
    (w : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (h : ∀ p, (∑ i, (A i).indicator (fun _ => w i) p) ≤ H) :
    (∑ i, w i * μ (B ∩ A i)) ≤ H * μ B := by
  classical
  let f (i : ι) := (A i).indicator (fun _ => w i)
  have hf (i : ι) : Measurable (f i) := measurable_const.indicator (hA i)
  have heq (i : ι) : (∫⁻ p, f i p ∂μ.restrict B) = w i * μ (B ∩ A i) := by
    simp [f, lintegral_indicator (hA i), Measure.restrict_apply (hA i), inter_comm]
  calc
    (∑ i, w i * μ (B ∩ A i)) = ∑ i, ∫⁻ p, f i p ∂μ.restrict B := by simp only [heq]
    _ = ∫⁻ p, ∑ i, f i p ∂μ.restrict B := by
      symm
      first
      | exact lintegral_finsetSum _ (fun i _ => (hf i).aemeasurable)
      | exact lintegral_finsetSum _ (fun i _ => hf i)
      | have hm : ∀ i ∈ (Finset.univ : Finset ι), AEMeasurable (f i) (μ.restrict B) :=
          fun i _ => (hf i).aemeasurable
        exact?
    _ ≤ ∫⁻ _, H ∂μ.restrict B := lintegral_mono h
    _ = H * μ B := by simp

/-- A ball-supported smoothing measure with planar disk marginals.
Only the upper bound on the marginal is needed. -/
def DiskKernel : Prop :=
  ∀ (y : Space) (t : ℝ), 0 < t → ∃ ν : Measure Space,
    1 ≤ ν (Metric.closedBall y t) ∧
    ∀ c : Cylinder, ENNReal.ofReal (Real.pi*t^2) * ν c.carrier ≤
      Measure.euclideanHausdorffMeasure 2 (c.base ∩ Metric.closedBall (projection c.axis y) t)

theorem shrink_ball {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ}
    (hr : 0 < r) (hρ : 0 < ρ) (hball : Metric.closedBall (0 : Space) r ⊆ K)
    {x : Space} (hx : x ∈ K) :
    Metric.closedBall ((r/(r+ρ)) • x) ((r/(r+ρ))*ρ) ⊆ K := by
  let a := r/(r+ρ)
  let b := ρ/(r+ρ)
  have hb : 0 < b := by dsimp [b]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a+b=1 := by dsimp [a,b]; rw [← add_div, div_self (by positivity)]
  have he : a*ρ = b*r := by dsimp [a,b]; ring
  intro z hz
  change dist z (a • x) ≤ a*ρ at hz
  rw [dist_eq_norm, he] at hz
  have hz' : b⁻¹ • (z-a • x) ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hb)]
    calc
      _ ≤ b⁻¹*(b*r) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hb.le)
      _ = r := by rw [← mul_assoc, inv_mul_cancel₀ hb.ne', one_mul]
  have H := hK hx hz' ha.le hb.le hab
  rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul] at H
  simpa only [add_sub_cancel] using H

theorem scaled_disk_iff {a ρ : ℝ} (ha : 0 < a) (u x p : Space) :
    p ∈ Metric.closedBall (projection u (a • x)) (a*ρ) ↔
      ‖projection u x-a⁻¹ • p‖ ≤ ρ := by
  have he : projection u (a • x) = a • projection u x := by
    simp [projection, real_inner_smul_right, smul_sub, smul_smul]
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, he]
  have he' : a • projection u x-p = a • (projection u x-a⁻¹ • p) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
  rw [he', norm_smul, Real.norm_eq_abs, abs_of_pos ha]
  exact ⟨fun h => le_of_not_gt (fun h' => (not_lt_of_ge h) (mul_lt_mul_of_pos_left h' ha)),
    fun h => mul_le_mul_of_nonneg_left h ha.le⟩

theorem smoothed_cover {ι : Type*} [Fintype ι] (kernel : DiskKernel)
    {K : Set Space} (hK : Convex ℝ K) {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ)
    (hball : Metric.closedBall (0 : Space) r ⊆ K)
    (x : ι → Space) (hx : ∀ i, x i ∈ K) (w : ι → ℝ≥0∞) (H : ℝ≥0∞)
    (hcap : ∀ u : Space, ‖u‖=1 → ∀ p : Space,
      (∑ i, if ‖projection u (x i)-p‖ ≤ ρ then w i else 0) ≤ H)
    {m : ℕ} (c : Fin m → Cylinder) (hc : Covers K c) :
    ENNReal.ofReal (Real.pi*((r/(r+ρ))*ρ)^2) * ∑ i, w i ≤
      H * ∑ j, Measure.euclideanHausdorffMeasure 2 (c j).base := by
  classical
  let a := r/(r+ρ)
  have ha : 0 < a := by dsimp [a]; positivity
  let t := a*ρ
  have ht : 0 < t := mul_pos ha hρ
  let Q := ENNReal.ofReal (Real.pi*t^2)
  let μ := Measure.euclideanHausdorffMeasure 2
  let D (j : Fin m) (i : ι) := Metric.closedBall (projection (c j).axis (a • x i)) t
  choose ν hm hk using fun i => kernel (a • x i) t ht
  have hone (i : ι) : 1 ≤ ∑ j, ν i (c j).carrier := by
    have incl : Metric.closedBall (a • x i) t ⊆ ⋃ j, (c j).carrier := by
      intro z hz
      exact Set.mem_iUnion.mpr (hc z (shrink_ball hK hr hρ hball (hx i) hz))
    exact (hm i).trans ((measure_mono incl).trans (measure_iUnion_fintype_le _ _))
  have hover (j : Fin m) (p : Space) :
      (∑ i, (D j i).indicator (fun _ => w i) p) ≤ H := by
    convert hcap (c j).axis (c j).unit_axis (a⁻¹ • p) using 1
    apply Finset.sum_congr rfl
    intro i _
    simp only [Set.indicator_apply, D, t, scaled_disk_iff ha]
  change Q * ∑ i, w i ≤ H * ∑ j, μ (c j).base
  calc
    Q * ∑ i, w i = ∑ i, w i * (Q * 1) := by simp [Finset.mul_sum, mul_comm]
    _ ≤ ∑ i, w i * (Q * ∑ j, ν i (c j).carrier) := by
      exact Finset.sum_le_sum (fun i _ => by gcongr; exact hone i)
    _ = ∑ j, ∑ i, w i * (Q * ν i (c j).carrier) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ ∑ j, ∑ i, w i * μ ((c j).base ∩ D j i) := by
      gcongr with j hj i hi
      exact hk i (c j)
    _ ≤ ∑ j, H * μ (c j).base := Finset.sum_le_sum (fun j _ =>
      weighted_overlap μ (c j).base (D j) (fun _ => isClosed_closedBall.measurableSet)
        w H (hover j))
    _ = H * ∑ j, μ (c j).base := (Finset.mul_sum ..).symm

end MeshCertificate

#find Measure.euclideanHausdorffMeasure _ = volume
#find volume (Metric.closedBall _ _) = _
#find ∫ x in _.._, (Real.sqrt (1-x^2))⁻¹ = _
```
