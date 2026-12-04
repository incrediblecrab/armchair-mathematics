```lean
open scoped BigOperators

namespace MildCertificate

section Slab
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def increment (B : X →L[ℝ] X →L[ℝ] Y) (w x : X) : Y :=
  B (w + x) x + B x w

private theorem bilinear_cap (B : X →L[ℝ] X →L[ℝ] Y) {K U V : ℝ}
    (hB : ‖B‖ ≤ K) {a b : X} (ha : ‖a‖ ≤ U) (hb : ‖b‖ ≤ V) :
    ‖B a b‖ ≤ K * U * V := by
  have hK := (norm_nonneg B).trans hB
  exact ((B a).le_opNorm b).trans
    (mul_le_mul ((B.le_opNorm a).trans (mul_le_mul hB ha (norm_nonneg a) hK))
      hb (norm_nonneg b) (mul_nonneg hK ((norm_nonneg a).trans ha)))

theorem increment_bound (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) :
    ‖increment B w x‖ ≤ K * (2 * W * R + R^2) := calc
  _ ≤ ‖B (w + x) x‖ + ‖B x w‖ := norm_add_le _ _
  _ ≤ K * (W + R) * R + K * R * W :=
    add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) hx)
      (bilinear_cap B hB hx hw)
  _ = _ := by ring

theorem increment_lipschitz (B : X →L[ℝ] X →L[ℝ] Y) {K W R : ℝ}
    (hB : ‖B‖ ≤ K) {w x y : X} (hw : ‖w‖ ≤ W) (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R) :
    ‖increment B w x - increment B w y‖ ≤ 2 * K * (W + R) * ‖x - y‖ := by
  have he : increment B w x - increment B w y =
      B (w + x) (x - y) + B (x - y) (w + y) := by
    simp only [increment, map_add, map_sub, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  calc
    _ ≤ ‖B (w + x) (x - y)‖ + ‖B (x - y) (w + y)‖ := norm_add_le _ _
    _ ≤ K * (W + R) * ‖x - y‖ + K * ‖x - y‖ * (W + R) :=
      add_le_add (bilinear_cap B hB ((norm_add_le _ _).trans (add_le_add hw hx)) le_rfl)
        (bilinear_cap B hB le_rfl ((norm_add_le _ _).trans (add_le_add hw hy)))
    _ = _ := by ring
end Slab

theorem polydisc_fixed_point {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)] [∀ i, CompleteSpace (X i)]
    (R : ι → ℝ) (hr : ∀ i, 0 < R i) (T : (∀ i, X i) → (∀ i, X i))
    (hball : ∀ x, (∀ i, ‖x i‖ ≤ R i) → ∀ i, ‖T x i‖ ≤ R i)
    (hdiff : ∀ x y, (∀ i, ‖x i‖ ≤ R i) → (∀ i, ‖y i‖ ≤ R i) →
      ∀ l : ℝ, 0 ≤ l → (∀ i, ‖x i - y i‖ ≤ R i * l) →
        ∀ i, ‖T x i - T y i‖ ≤ R i * (3 / 4 * l)) :
    ∃ x, (∀ i, ‖x i‖ ≤ R i) ∧ T x = x := by
  let S (i : ι) := ↥(Metric.closedBall (0 : X i) 1)
  letI (i : ι) : CompleteSpace (S i) := Metric.isClosed_closedBall.completeSpace_coe
  letI : Nonempty (∀ i, S i) := ⟨fun i => ⟨0, by simp [Metric.mem_closedBall]⟩⟩
  let u (x : ∀ i, S i) (i : ι) : X i := R i • (x i : X i)
  have hu (x : ∀ i, S i) (i : ι) : ‖u x i‖ ≤ R i := by
    have h : ‖(x i : X i)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (x i).2
    simpa only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (hr i), mul_one] using
      mul_le_mul_of_nonneg_left h (hr i).le
  let F (x : ∀ i, S i) (i : ι) : S i :=
    ⟨(R i)⁻¹ • T (u x) i, by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hr i))]
      calc
        _ ≤ (R i)⁻¹ * R i :=
          mul_le_mul_of_nonneg_left (hball _ (hu x) i) (inv_pos.mpr (hr i)).le
        _ = 1 := inv_mul_cancel₀ (hr i).ne'⟩
  let c : NNReal := ⟨3 / 4, by norm_num⟩
  have hf : ContractingWith c F := by
    refine ⟨by norm_num [c], LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (F x) (F y) ≤ (3 / 4 : ℝ) * dist x y
    apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).2
    intro i
    have hv (j : ι) : ‖u x j - u y j‖ ≤ R j * dist x y := by
      change ‖R j • (x j : X j) - R j • (y j : X j)‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (hr j)]
      apply mul_le_mul_of_nonneg_left _ (hr j).le
      rw [← dist_eq_norm]
      exact dist_le_pi_dist x y j
    change dist ((R i)⁻¹ • T (u x) i) ((R i)⁻¹ • T (u y) i) ≤ _
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hr i))]
    calc
      _ ≤ (R i)⁻¹ * (R i * (3 / 4 * dist x y)) :=
        mul_le_mul_of_nonneg_left (hdiff _ _ (hu x) (hu y) _ dist_nonneg hv i)
          (inv_pos.mpr (hr i)).le
      _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hr i).ne', one_mul]
  let x := ContractingWith.fixedPoint F hf
  have hx : F x = x := hf.fixedPoint_isFixedPt
  refine ⟨u x, hu x, funext fun i => ?_⟩
  have h : (R i)⁻¹ • T (u x) i = (x i : X i) :=
    congrArg (fun z : ∀ j, S j => (z i : X i)) hx
  change T (u x) i = R i • (x i : X i)
  rw [← h, smul_smul, mul_inv_cancel₀ (hr i).ne', one_smul]

end MildCertificate
```
