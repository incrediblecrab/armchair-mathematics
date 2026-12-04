```lean
open MeasureTheory

namespace HelicalAnnulus

theorem annular_moments {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w r : X → ℝ) {l h : ℝ} (hl : 0 ≤ l) (hlh : l ≤ h)
    (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hsupp : ∀ᵐ x ∂μ, w x = 0 ∨ (l ≤ r x ∧ r x ≤ h))
    (hA : Integrable w μ) (hZ : Integrable (fun x => w x * r x) μ)
    (hD : Integrable (fun x => w x * (r x)^2) μ) :
    4*l*h*(∫ x, w x ∂μ)*(∫ x, w x * (r x)^2 ∂μ) ≤
      (l+h)^2*(∫ x, w x * r x ∂μ)^2 := by
  let A := ∫ x, w x ∂μ
  let Z := ∫ x, w x * r x ∂μ
  let D := ∫ x, w x * (r x)^2 ∂μ
  have hi₁ : Integrable (fun x => (l+h) * (w x * r x)) μ := hZ.const_mul _
  have hi₂ : Integrable (fun x => (l*h) * w x) μ := hA.const_mul _
  have hb : (∫ x, w x * (r x)^2 ∂μ) ≤
      ∫ x, (l+h) * (w x * r x) - (l*h) * w x ∂μ := by
    apply integral_mono_ae hD (hi₁.sub hi₂)
    filter_upwards [hw, hsupp] with x hx hxr
    change w x * (r x)^2 ≤ (l+h) * (w x * r x) - (l*h) * w x
    rcases hxr with hz | ⟨hx₁, hx₂⟩
    · simp [hz]
    · nlinarith only [mul_nonneg hx
        (mul_nonneg (sub_nonneg.mpr hx₁) (sub_nonneg.mpr hx₂))]
  rw [integral_sub hi₁ hi₂] at hb
  simp only [integral_const_mul] at hb
  change D ≤ (l+h)*Z - (l*h)*A at hb
  have hAn : 0 ≤ A := integral_nonneg_of_ae hw
  have hDn : 0 ≤ D := by
    apply integral_nonneg_of_ae
    filter_upwards [hw] with x hx
    exact mul_nonneg hx (sq_nonneg _)
  have hlo : 0 ≤ D + l*h*A :=
    add_nonneg hDn (mul_nonneg (mul_nonneg hl (hl.trans hlh)) hAn)
  have hhi : D + l*h*A ≤ (l+h)*Z := by linarith only [hb]
  have hsq := pow_le_pow_left₀ hlo hhi 2
  change 4*l*h*A*D ≤ (l+h)^2*Z^2
  nlinarith only [hsq, sq_nonneg (D - l*h*A)]

theorem width_of_annular_moments {l h A Z D : ℝ}
    (hl : 0 < l) (hlh : l ≤ h) (hA : 0 < A) (hD : 0 < D)
    (hm : 4*l*h*A*D ≤ (l+h)^2*Z^2) :
    1 - Z^2/(A*D) ≤ ((h-l)/(l+h))^2 := by
  have hs : 0 < l+h := by linarith
  have hAD := mul_pos hA hD
  have hc : (l+h)^2 - (h-l)^2 ≤ Z^2*(l+h)^2/(A*D) := by
    apply (le_div_iff₀ hAD).2
    nlinarith only [hm]
  rw [div_pow]
  apply (le_div_iff₀ (pow_pos hs 2)).2
  rw [sub_mul, one_mul, div_mul_eq_mul_div]
  linarith only [hc]

-- The absolute transfer estimate implies the signed exposure bound without
-- a factor of two. Individual sectors may vanish; only the totals are positive.
theorem exposure_of_transfer {Ap Am Dp Dm rp rm K S η : ℝ}
    (hp : 0 ≤ Ap) (hm : 0 ≤ Am) (hdp : 0 ≤ Dp) (hdm : 0 ≤ Dm)
    (hA : 0 < Ap+Am) (hD : 0 < Dp+Dm) (hη : 0 ≤ η)
    (hS : |S| ≤ K * Real.sqrt (Dp*Dm) *
      (Real.sqrt Ap * rp + Real.sqrt Am * rm)) :
    (max (S - η*(Dp+Dm)) 0)^2 / ((Ap+Am)*(Dp+Dm)) ≤
      K^2 * (Dp+Dm) * ((Dp/(Dp+Dm))*(Dm/(Dp+Dm))) * (rp^2+rm^2) := by
  have hcut : max (S - η*(Dp+Dm)) 0 ≤ K * Real.sqrt (Dp*Dm) *
      (Real.sqrt Ap * rp + Real.sqrt Am * rm) := by
    apply max_le
    · linarith only [le_abs_self S, hS, mul_nonneg hη hD.le]
    · exact (abs_nonneg S).trans hS
  have hcs : (Real.sqrt Ap * rp + Real.sqrt Am * rm)^2 ≤
      (Ap+Am)*(rp^2+rm^2) := by
    calc
      _ ≤ (Real.sqrt Ap * rp + Real.sqrt Am * rm)^2 +
          (Real.sqrt Ap * rm - Real.sqrt Am * rp)^2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      _ = ((Real.sqrt Ap)^2 + (Real.sqrt Am)^2)*(rp^2+rm^2) := by ring
      _ = _ := by rw [Real.sq_sqrt hp, Real.sq_sqrt hm]
  have hnum : (max (S - η*(Dp+Dm)) 0)^2 ≤
      K^2*(Dp*Dm)*((Ap+Am)*(rp^2+rm^2)) := by
    calc
      _ ≤ (K * Real.sqrt (Dp*Dm) * (Real.sqrt Ap * rp + Real.sqrt Am * rm))^2 :=
        pow_le_pow_left₀ (le_max_right _ _) hcut 2
      _ = K^2*(Dp*Dm)*(Real.sqrt Ap * rp + Real.sqrt Am * rm)^2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hdp hdm)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (mul_nonneg (sq_nonneg _) (mul_nonneg hdp hdm))
  calc
    _ ≤ K^2*(Dp*Dm)*((Ap+Am)*(rp^2+rm^2)) / ((Ap+Am)*(Dp+Dm)) :=
      div_le_div_of_nonneg_right hnum (mul_pos hA hD).le
    _ = _ := by field_simp [hA.ne', hD.ne'] <;> ring

end HelicalAnnulus
```
