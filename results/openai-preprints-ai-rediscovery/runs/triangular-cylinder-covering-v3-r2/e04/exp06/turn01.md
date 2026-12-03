```lean
namespace MeshCertificate

theorem optimal_loss (r e ρ : ℝ) (hr : 0 < r) (he : 0 < e) (hρ : 0 < ρ) :
    (1 + Real.sqrt (e/r))^2 ≤ (1 + ρ/r) * (1 + e/ρ) := by
  let t := Real.sqrt (e/r)
  have ht : t^2 = e/r := Real.sq_sqrt (by positivity)
  have ht' : r*t^2 = e := by rw [ht]; field_simp
  change (1+t)^2 ≤ _
  rw [← ht']
  field_simp [hr.ne', hρ.ne']
  nlinarith [sq_nonneg (ρ-r*t)]

theorem corrected_mass (M r e : ℝ) (hr : 0 < r) (he : 0 < e) :
    let ρ := Real.sqrt (r*e)
    M * (r/(r+ρ))^2 * (ρ/(ρ+e))^2 = M/(1+Real.sqrt (e/r))^4 := by
  let t := Real.sqrt (e/r)
  have ht : 0 < t := Real.sqrt_pos.2 (div_pos he hr)
  have ht' : r*t^2 = e := by
    dsimp [t]
    rw [Real.sq_sqrt (div_nonneg he.le hr.le)]
    field_simp
  have hs : Real.sqrt (r*e) = r*t := by
    rw [show r*e = (r*t)^2 by rw [← ht']; ring,
      Real.sqrt_sq (mul_nonneg hr.le ht.le)]
  change M * (r/(r+Real.sqrt (r*e)))^2 *
    (Real.sqrt (r*e)/(Real.sqrt (r*e)+e))^2 = M/(1+t)^4
  rw [hs, ← ht']
  field_simp <;> ring

private theorem proj_sub (v x y : Space) :
    projection v (x-y) = projection v x - projection v y := by
  simp only [projection, inner_sub_right, sub_smul]
  abel

private theorem proj_smul (v x : Space) (a : ℝ) :
    projection v (a • x) = a • projection v x := by
  simp [projection, real_inner_smul_right, smul_sub, smul_smul, mul_comm]

private theorem proj_self (v : Space) (hv : ‖v‖ = 1) : projection v v = 0 := by
  simp [projection, real_inner_self_eq_norm_sq, hv]

theorem proj_contract (v x : Space) (hv : ‖v‖ = 1) :
    ‖projection v x‖ ≤ ‖x‖ := by
  have hvv : inner ℝ v v = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hx : ‖projection v x‖^2 = ‖x‖^2 - (inner ℝ v x)^2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [projection, inner_sub_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, hvv, real_inner_comm x v, real_inner_self_eq_norm_sq]
    ring
  nlinarith [sq_nonneg (inner ℝ v x), norm_nonneg x, norm_nonneg (projection v x)]

theorem transport_disk (u v x a : Space) (R δ ρ : ℝ)
    (hv : ‖v‖ = 1) (hu : ‖u‖ = 1) (huv : ‖u-v‖ ≤ δ)
    (hx : ‖x‖ ≤ R) (ha : ‖projection u x-a‖ ≤ ρ) :
    ‖projection v x - projection v a‖ ≤ ρ + R*δ := by
  have hd : ‖projection v u‖ ≤ δ := by
    have H := proj_contract v (u-v) hv
    rw [proj_sub, proj_self v hv, sub_zero] at H
    exact H.trans huv
  have hc : |inner ℝ u x| ≤ R := by
    have H := abs_real_inner_le_norm u x
    rw [hu, one_mul] at H
    exact H.trans hx
  have hid : projection v x - projection v a =
      projection v (projection u x-a) + (inner ℝ u x) • projection v u := by
    rw [proj_sub, projection, proj_sub, proj_smul]
    abel
  rw [hid]
  calc
    _ ≤ ‖projection v (projection u x-a)‖ + ‖(inner ℝ u x) • projection v u‖ :=
      norm_add_le _ _
    _ ≤ ρ + R*δ := by
      rw [norm_smul, Real.norm_eq_abs]
      exact add_le_add ((proj_contract _ _ hv).trans ha)
        (mul_le_mul hc hd (norm_nonneg _) ((abs_nonneg _).trans hc))

end MeshCertificate
```
