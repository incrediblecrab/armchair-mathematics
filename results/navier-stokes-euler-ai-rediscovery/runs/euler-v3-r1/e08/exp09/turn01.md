```lean
namespace ShrinkingSwirl

-- B = V + y/2, W = ε ωθ, G = Γ, and s is logarithmic time.
theorem local_current
    {B C W G : ℝ → ℝ → ℝ → ℝ} {f F : ℝ → ℝ}
    {r z s br cz wr wz ws gr gz gs df : ℝ}
    (hB : HasDerivAt (fun x => B x z s) br r)
    (hC : HasDerivAt (fun x => C r x s) cz z)
    (hwR : HasDerivAt (fun x => W x z s) wr r)
    (hwZ : HasDerivAt (fun x => W r x s) wz z)
    (hwS : HasDerivAt (W r z) ws s)
    (hgR : HasDerivAt (fun x => G x z s) gr r)
    (hgZ : HasDerivAt (fun x => G r x s) gz z)
    (hgS : HasDerivAt (G r z) gs s)
    (hf : HasDerivAt f df (G r z s))
    (hF : HasDerivAt F (2 * G r z s * f (G r z s)) (G r z s))
    (hdiv : br + cz = 3 / 2 - B r z s / r)
    (hG : gs + B r z s * gr + C r z s * gz = 0)
    (hW : ws + B r z s * wr + C r z s * wz =
      (B r z s / r - 3 / 2) * W r z s + 2 * G r z s * gz / r ^ 3) :
    let m := fun R Z t => W R Z t * f (G R Z t)
    deriv (m r z) s +
      deriv (fun R => B R z s * m R z s) r +
      deriv (fun Z => C r Z s * m r Z s - F (G r Z s) / r ^ 3) z = 0 := by
  dsimp only
  rw [(hwS.mul (hf.comp s hgS)).deriv,
    (hB.mul (hwR.mul (hf.comp r hgR))).deriv,
    ((hC.mul (hwZ.mul (hf.comp z hgZ))).sub ((hF.comp z hgZ).div_const (r ^ 3))).deriv]
  linear_combination
    f (G r z s) * hW + W r z s * df * hG + W r z s * f (G r z s) * hdiv

-- In the affine core, J_R = 0 and J_Z = -k with k = F(γ R²)/R³.
theorem affine_column {χ dχ : ℝ → ℝ} {H k : ℝ}
    (hd : ∀ Z ∈ uIcc 0 H, HasDerivAt χ (dχ Z) Z)
    (hi : IntervalIntegrable dχ volume 0 H) (htop : χ H = 0) :
    (∫ Z in 0..H, dχ Z * (-k)) = χ 0 * k := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, htop]
  ring

end ShrinkingSwirl
```
