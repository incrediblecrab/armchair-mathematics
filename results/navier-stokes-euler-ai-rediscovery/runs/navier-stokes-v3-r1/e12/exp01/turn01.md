```lean
open MeasureTheory

namespace HelicalWidth

-- For one helicity take r = |ξ| and w = |ξ| |û±|².
theorem residual_moment {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (w r : X → ℝ) (hA : Integrable w μ)
    (hZ : Integrable (fun x => w x * r x) μ)
    (hD : Integrable (fun x => w x * (r x)^2) μ) (k : ℝ) :
    (∫ x, w x * (r x - k)^2 ∂μ) =
      (∫ x, w x * (r x)^2 ∂μ) - (2*k) * (∫ x, w x * r x ∂μ) +
        k^2 * (∫ x, w x ∂μ) := by
  have hex (x : X) : w x * (r x - k)^2 =
      (w x * (r x)^2 - (2*k) * (w x * r x)) + k^2 * w x := by ring
  simp_rw [hex]
  rw [integral_add (hD.sub (hZ.const_mul (2*k))) (hA.const_mul (k^2)),
      integral_sub hD (hZ.const_mul (2*k))]
  simp only [integral_const_mul]

theorem optimal_center {A Z D : ℝ} (hA : 0 < A) (hD : 0 < D)
    (Q : ℝ → ℝ) (hQ : ∀ k, Q k = D - (2*k)*Z + k^2*A) :
    Q (Z/A) = D * (1 - Z^2/(A*D)) ∧ ∀ k, Q (Z/A) ≤ Q k := by
  have hs (k : ℝ) :
      Q k = D * (1 - Z^2/(A*D)) + A * (k - Z/A)^2 := by
    rw [hQ]
    field_simp [hA.ne', hD.ne'] <;> ring
  have hc : Q (Z/A) = D * (1 - Z^2/(A*D)) := by simpa using hs (Z/A)
  refine ⟨hc, fun k => ?_⟩
  rw [hc, hs k]
  exact le_add_of_nonneg_right (mul_nonneg hA.le (sq_nonneg _))

-- A center chosen from just the annulus endpoints, independent of the other helicity.
theorem annulus_center {l h r : ℝ} (hl : 0 < l) (hlr : l ≤ r) (hrh : r ≤ h) :
    |r - 2*l*h/(l+h)| ≤ ((h-l)/(l+h)) * r := by
  have hh : 0 ≤ h := hl.le.trans (hlr.trans hrh)
  have hp : 0 < l+h := by linarith
  have he : r - 2*l*h/(l+h) = ((l+h)*r - 2*l*h)/(l+h) := by
    field_simp [hp.ne'] <;> ring
  rw [he, abs_div, abs_of_pos hp]
  have hb : |(l+h)*r - 2*l*h| ≤ (h-l)*r := by
    apply abs_le.mpr
    constructor
    · nlinarith [mul_nonneg hh (sub_nonneg.mpr hlr)]
    · nlinarith [mul_nonneg hl.le (sub_nonneg.mpr hrh)]
  calc
    _ ≤ (h-l)*r/(l+h) := div_le_div_of_nonneg_right hb hp.le
    _ = _ := by ring

end HelicalWidth
```
