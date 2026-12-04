```lean
namespace AxialStretch

noncomputable def kernel (T s : ℝ) : ℝ :=
  ((1 - s)^2 / (1 - T) - (1 - T)^2 / (1 - s)) / 3

theorem kernel_nonneg {s T : ℝ} (hs : s ≤ T) (hT : T < 1) :
    0 ≤ kernel T s := by
  have hb : 0 < 1 - T := sub_pos.mpr hT
  have ha : 0 < 1 - s := sub_pos.mpr (hs.trans_lt hT)
  have hc := pow_le_pow_left₀ hb.le (show 1 - T ≤ 1 - s by linarith) 3
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  apply (div_le_div_iff₀ ha hb).2
  linarith only [hc]

theorem signed_loss {T : ℝ} (ht : 0 ≤ T) (hT : T < 1)
    {J V pzz : ℝ → ℝ}
    (j₀ : J 0 = 1) (v₀ : V 0 = 1)
    (dj : ∀ s ∈ uIcc 0 T, HasDerivAt J (V s) s)
    (dv : ∀ s ∈ uIcc 0 T, HasDerivAt V (-(pzz s) * J s) s)
    (cp : ContinuousOn pzz (uIcc 0 T)) :
    (∫ s in 0..T, kernel T s * J s * (pzz s + 2 / (1 - s)^2)) =
      1 / (1 - T) - J T := by
  have hb : 1 - T ≠ 0 := (sub_pos.mpr hT).ne'
  have ha (s : ℝ) (hs : s ∈ uIcc 0 T) : 1 - s ≠ 0 := by
    rw [uIcc_of_le ht] at hs
    exact (sub_pos.mpr (hs.2.trans_lt hT)).ne'
  have dx (s : ℝ) : HasDerivAt (fun t : ℝ => 1 - t) (-1) s := by
    convert (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s) using 1 <;>
      first | rfl | norm_num [Pi.sub_def, id]
  let B := fun s : ℝ =>
    ((-2) * (1 - s) / (1 - T) - (1 - T)^2 / (1 - s)^2) / 3
  have dk (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt (kernel T) (B s) s := by
    convert ((((dx s).pow 2).div_const (1 - T)).sub
      ((hasDerivAt_const s ((1 - T)^2)).div (dx s) (ha s hs))).div_const 3 using 1 <;>
      first | rfl | (dsimp [B, kernel]; field_simp [hb, ha s hs] <;> ring)
  have db (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt B (2 * kernel T s / (1 - s)^2) s := by
    convert ((((dx s).const_mul (-2 : ℝ)).div_const (1 - T)).sub
      ((hasDerivAt_const s ((1 - T)^2)).div ((dx s).pow 2)
        (pow_ne_zero 2 (ha s hs)))).div_const 3 using 1 <;>
      first | rfl | (dsimp [B, kernel]; field_simp [hb, ha s hs] <;> ring)
  have dw (s : ℝ) (hs : s ∈ uIcc 0 T) :
      HasDerivAt (fun t => B t * J t - kernel T t * V t)
        (kernel T s * J s * (pzz s + 2 / (1 - s)^2)) s := by
    convert ((db s hs).mul (dj s hs)).sub ((dk s hs).mul (dv s hs)) using 1 <;>
      first | rfl | ring
  have ck : ContinuousOn (kernel T) (uIcc 0 T) :=
    fun s hs => (dk s hs).continuousAt.continuousWithinAt
  have cj : ContinuousOn J (uIcc 0 T) :=
    fun s hs => (dj s hs).continuousAt.continuousWithinAt
  have cr : ContinuousOn (fun s : ℝ => 2 / (1 - s)^2) (uIcc 0 T) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      (fun s hs => pow_ne_zero 2 (ha s hs))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt dw
    (((ck.mul cj).mul (cp.add cr)).intervalIntegrable)]
  simp only [B, kernel, j₀, v₀, sub_zero, one_pow, div_one, mul_one]
  field_simp [hb] <;> ring

theorem doubling_iff {J V pzz : ℝ → ℝ}
    (j₀ : J 0 = 1) (v₀ : V 0 = 1)
    (dj : ∀ s ∈ uIcc 0 (3/5 : ℝ), HasDerivAt J (V s) s)
    (dv : ∀ s ∈ uIcc 0 (3/5 : ℝ), HasDerivAt V (-(pzz s) * J s) s)
    (cp : ContinuousOn pzz (uIcc 0 (3/5 : ℝ))) :
    2 ≤ J (3/5) ↔
      (∫ s in (0 : ℝ)..(3/5), kernel (3/5) s * J s *
        (pzz s + 2 / (1 - s)^2)) ≤ 1/2 := by
  rw [signed_loss (by norm_num) (by norm_num) j₀ v₀ dj dv cp]
  constructor <;> intro h <;> linarith

end AxialStretch
```
