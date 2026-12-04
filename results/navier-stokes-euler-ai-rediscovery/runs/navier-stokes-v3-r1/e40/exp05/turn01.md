```lean
namespace ResponseAudit

variable {E : Type*} [AddCommGroup E]

def residual (A : E →+ E) (B : E →+ E →+ E) (g u : E) : E :=
  A u + B u u - g

def linearized (A : E →+ E) (B : E →+ E →+ E) (w z : E) : E :=
  A z + B w z + B z w

theorem residual_add (A : E →+ E) (B : E →+ E →+ E) (g w z : E) :
    residual A B g (w + z) =
      residual A B g w + linearized A B w z + B z z := by
  simp only [residual, linearized, map_add, AddMonoidHom.add_apply]
  abel

theorem exact_response (A : E →+ E) (B : E →+ E →+ E) (g w z : E)
    (hz : linearized A B w z = -residual A B g w) :
    residual A B g (w + z) = B z z := by
  rw [residual_add, hz, add_neg_cancel, zero_add]

theorem truncated_response (A : E →+ E) (B : E →+ E →+ E) (g w z δ : E)
    (hz : linearized A B w z = -residual A B g w) :
    residual A B g (w + (z + δ)) =
      B z z + linearized A B (w + z) δ + B δ δ := by
  rw [← add_assoc, residual_add, exact_response A B g w z hz]

end ResponseAudit

#check MeasureTheory.integral_prod_symm
#check MeasureTheory.integral_integral_swap
#check MeasureTheory.integral_prod
#check MeasureTheory.integral_mono_ae
#check MeasureTheory.integral_congr_ae
#check MeasureTheory.Integrable.integral_prod_right
#check MeasureTheory.integral_const_mul
#check MeasureTheory.integral_mul_const
#check intervalIntegral.integral_mono_on
#check intervalIntegral.integral_deriv_eq_sub'
#check intervalIntegral.integral_hasDerivAt_right
#check intermediate_value_Icc
```
