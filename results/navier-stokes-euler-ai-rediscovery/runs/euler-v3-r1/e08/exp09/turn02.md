```lean
namespace ShrinkingSwirl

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
  have ht := (hwS.mul (hf.comp s hgS)).deriv
  have hr := (hB.mul (hwR.mul (hf.comp r hgR))).deriv
  have hz := ((hC.mul (hwZ.mul (hf.comp z hgZ))).sub
    ((hF.comp z hgZ).div_const (r ^ 3))).deriv
  change deriv (fun t => W r z t * f (G r z t)) s = _ at ht
  change deriv (fun R => B R z s * (W R z s * f (G R z s))) r = _ at hr
  change deriv (fun Z => C r Z s * (W r Z s * f (G r Z s)) -
    F (G r Z s) / r ^ 3) z = _ at hz
  rw [ht, hr, hz]
  dsimp only [Pi.mul_apply, Function.comp_apply]
  linear_combination
    f (G r z s) * hW + W r z s * df * hG + W r z s * f (G r z s) * hdiv

theorem affine_column {χ dχ : ℝ → ℝ} {H k : ℝ}
    (hd : ∀ Z ∈ uIcc 0 H, HasDerivAt χ (dχ Z) Z)
    (hi : IntervalIntegrable dχ volume 0 H) (htop : χ H = 0) :
    (∫ Z in 0..H, dχ Z * (-k)) = χ 0 * k := by
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, htop]
  ring

theorem annular_flux {φ : ℝ → ℝ} {c d A : ℝ} (hc : 0 < c) (hcd : c ≤ d)
    (hi : IntervalIntegrable φ volume c d)
    (hl : ∀ R ∈ Icc c d, A / R ^ 3 ≤ φ R) :
    A / 2 * (1 / c ^ 2 - 1 / d ^ 2) ≤ ∫ R in c..d, φ R := by
  let K := fun R : ℝ => (-(A / 2)) / R ^ 2
  have pos (R : ℝ) (hR : R ∈ uIcc c d) : 0 < R := by
    rw [uIcc_of_le hcd] at hR
    exact hc.trans_le hR.1
  have hd (R : ℝ) (hR : R ∈ uIcc c d) : HasDerivAt K (A / R ^ 3) R := by
    convert (hasDerivAt_const R (-(A / 2))).div ((hasDerivAt_id R).pow 2)
      (pow_ne_zero 2 (pos R hR).ne') using 1 <;>
      first | rfl | (dsimp; field_simp [(pos R hR).ne'] <;> ring)
  have cc : ContinuousOn (fun R : ℝ => A / R ^ 3) (uIcc c d) :=
    continuousOn_const.div (continuousOn_id.pow 3)
      (fun R hR => pow_ne_zero 3 (pos R hR).ne')
  calc
    _ = K d - K c := by dsimp [K]; ring
    _ = ∫ R in c..d, A / R ^ 3 :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hd cc.intervalIntegrable).symm
    _ ≤ _ := intervalIntegral.integral_mono_on hcd cc.intervalIntegrable hi hl

theorem returning_moment {M J Q : ℝ → ℝ} {a b L : ℝ} (hab : a ≤ b)
    (hm : ∀ s ∈ uIcc a b, HasDerivAt M (J s - Q s) s)
    (iJ : IntervalIntegrable J volume a b) (iQ : IntervalIntegrable Q volume a b)
    (hret : M b = M a) (hQ : ∀ s ∈ Icc a b, L ≤ Q s) :
    (b - a) * L ≤ ∫ s in a..b, J s := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hm (iJ.sub iQ)
  rw [intervalIntegral.integral_sub iJ iQ, hret, sub_self] at he
  have hb : (∫ _s in a..b, L) ≤ ∫ s in a..b, Q s :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const iQ hQ
  rw [intervalIntegral.integral_const, smul_eq_mul] at hb
  linarith

end ShrinkingSwirl
```
