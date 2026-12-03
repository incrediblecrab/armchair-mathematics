```lean
open scoped Topology

#check spectrum.mem_iff
#check spectrum.norm_le_norm_of_mem
#check spectrum.le_nnnorm_of_mem
#check spectrum.norm_le_norm
#check spectrum.not_isUnit_sub_of_mem
#check Commute.isUnit_mul_iff
#check isUnit_of_mul_isUnit_left
#check isUnit_of_mul_isUnit_right
#check Commute.sub_left
#check Commute.sub_right
#check Commute.algebraMap_left
#check Algebra.commutes
#check Algebra.algebraMap_eq_smul_one
#check Int.induction_on
#check zpow_add
#check zpow_add₀
#check zpow_sub₀
#check Units.val_mul
#check Units.val_inv_mul
#check Units.mul_inv
#check Units.inv_mul
#check spectrum.map_polynomial_aeval
#check fourier_one
#check fourier_zsmul
#check fourier_add
#check fourier_zero
#check Circle.norm_coe
#check Summable.of_norm

section
variable {R : Type} [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
example {a : R} {z : ℂ} (hz : z ∈ spectrum ℂ a) : ‖z‖ ≤ ‖a‖ := by
  exact?
example {a : R} {z : ℂ} (hz : z ∈ spectrum ℂ a) :
    ¬ IsUnit (algebraMap ℂ R z - a) := hz
end
```
