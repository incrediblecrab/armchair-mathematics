```lean
namespace SwirlWinding

theorem generated_strain_pairing {F W dW η₀ η₁ : ℝ → ℝ} {a b : ℝ}
    (hF : ∀ q ∈ uIcc a b, HasDerivAt F (η₁ q - η₀ q) q)
    (hW : ∀ q ∈ uIcc a b, HasDerivAt W (dW q) q)
    (cη : ContinuousOn (fun q => η₁ q - η₀ q) (uIcc a b))
    (cdW : ContinuousOn dW (uIcc a b)) (ha : W a = 0) (hb : W b = 0) :
    (∫ q in a..b, W q * (η₁ q - η₀ q)) = -(∫ q in a..b, F q * dW q) := by
  have cF : ContinuousOn F (uIcc a b) :=
    fun q hq => (hF q hq).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (uIcc a b) :=
    fun q hq => (hW q hq).continuousAt.continuousWithinAt
  have c₁ : ContinuousOn (fun q => W q * (η₁ q - η₀ q)) (uIcc a b) := cW.mul cη
  have c₂ : ContinuousOn (fun q => F q * dW q) (uIcc a b) := cF.mul cdW
  have hprod (q : ℝ) (hq : q ∈ uIcc a b) :
      HasDerivAt (fun s => F s * W s)
        (W q * (η₁ q - η₀ q) + F q * dW q) q := by
    convert (hF q hq).mul (hW q hq) using 1 <;> first | rfl | ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod
    (c₁.add c₂).intervalIntegrable
  rw [intervalIntegral.integral_add c₁.intervalIntegrable c₂.intervalIntegrable,
    ha, hb, mul_zero, mul_zero, sub_zero] at he
  linarith only [he]

theorem chart_jacobian {r Γr Γz rg zg rq zq : ℝ}
    (hr : r ≠ 0) (hg : Γr * rg + Γz * zg = 1)
    (hq₁ : rq = -Γz / r) (hq₂ : zq = Γr / r) :
    r * (rg * zq - rq * zg) = 1 := by
  rw [hq₁, hq₂, ← hg]
  field_simp [hr] <;> ring

theorem lifted_angle_derivative {r θ : ℝ → ℝ} {q ωx ωy : ℝ}
    (hr : DifferentiableAt ℝ r q) (hθ : DifferentiableAt ℝ θ q)
    (hp : r q ≠ 0)
    (hx : HasDerivAt (fun s => r s * Real.cos (θ s)) ωx q)
    (hy : HasDerivAt (fun s => r s * Real.sin (θ s)) ωy q) :
    HasDerivAt θ ((Real.cos (θ q) * ωy - Real.sin (θ q) * ωx) / r q) q := by
  have hx' := hx.unique (hr.hasDerivAt.mul ((Real.hasDerivAt_cos (θ q)).comp q hθ.hasDerivAt))
  have hy' := hy.unique (hr.hasDerivAt.mul ((Real.hasDerivAt_sin (θ q)).comp q hθ.hasDerivAt))
  have he : (Real.cos (θ q) * ωy - Real.sin (θ q) * ωx) / r q = deriv θ q := by
    apply (div_eq_iff hp).2
    rw [hx', hy']
    calc
      _ = (deriv θ q * r q) * (Real.sin (θ q) ^ 2 + Real.cos (θ q) ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]
  rw [he]
  exact hθ.hasDerivAt

end SwirlWinding
```
