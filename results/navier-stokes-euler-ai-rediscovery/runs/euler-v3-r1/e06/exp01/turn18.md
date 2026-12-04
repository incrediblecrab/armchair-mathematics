```lean
namespace VortexTube

-- z is the displacement between the two times, projected on one fixed
-- direction per line. Only the endpoint vorticities enter its q derivative.
-- The constant is attained by z(q) = h * (q - S/2).
theorem endpoint_displacement_cost {z d : ℝ → ℝ} {S h : ℝ}
    (hS : 0 ≤ S) (hh : 0 ≤ h)
    (hz : ∀ q ∈ uIcc 0 S, HasDerivAt z (d q) q)
    (cd : ContinuousOn d (uIcc 0 S))
    (hl : ∀ q ∈ Icc 0 S, h ≤ d q) :
    h ^ 2 * S ^ 3 / 12 ≤ ∫ q in 0..S, z q ^ 2 := by
  let m := fun q : ℝ => q - S / 2
  let w := fun q : ℝ => q * (S - q)
  let k := fun q : ℝ => z q - h * m q
  let F := fun q : ℝ => (h ^ 2 / 3) * m q ^ 3 - h * (w q * k q)
  let g := fun q : ℝ =>
    h ^ 2 * m q ^ 2 - h * ((S - 2 * q) * k q + w q * (d q - h))
  have dm (q : ℝ) : HasDerivAt m 1 q := (hasDerivAt_id q).sub_const (S / 2)
  have dw (q : ℝ) : HasDerivAt w (S - 2 * q) q := by
    have dn : HasDerivAt (fun x : ℝ => S - x) (-1) q := by
      convert (hasDerivAt_const q S).sub (hasDerivAt_id q) using 1 <;>
        first | rfl | norm_num [Pi.sub_def, id]
    convert (hasDerivAt_id q).mul dn using 1 <;>
      first | rfl | (simp only [id_eq]; ring)
  have hF (q : ℝ) (hq : q ∈ uIcc 0 S) : HasDerivAt F (g q) q := by
    have dk : HasDerivAt k (d q - h) q := by
      convert (hz q hq).sub ((dm q).const_mul h) using 1 <;> first | rfl | ring
    convert (((dm q).pow 3).const_mul (h ^ 2 / 3)).sub
      (((dw q).mul dk).const_mul h) using 1 <;>
      first | rfl | (simp only [g, Nat.cast_ofNat, Nat.reduceSub]; ring)
  have cz : ContinuousOn z (uIcc 0 S) :=
    fun q hq => (hz q hq).continuousAt.continuousWithinAt
  have cg : ContinuousOn g (uIcc 0 S) := by
    dsimp [g, k, w, m]
    fun_prop
  have hi : (∫ q in 0..S, g q) ≤ ∫ q in 0..S, z q ^ 2 := by
    apply intervalIntegral.integral_mono_on hS cg.intervalIntegrable
      (cz.pow 2).intervalIntegrable
    intro q hq
    have hw := mul_nonneg (mul_nonneg hh (mul_nonneg hq.1 (sub_nonneg.mpr hq.2)))
      (sub_nonneg.mpr (hl q hq))
    dsimp [g, k, w, m]
    nlinarith only [hw, sq_nonneg (z q - h * (q - S / 2))]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF cg.intervalIntegrable] at hi
  calc
    h ^ 2 * S ^ 3 / 12 = F S - F 0 := by dsimp [F, m, w, k]; ring
    _ ≤ _ := hi

end VortexTube
```
