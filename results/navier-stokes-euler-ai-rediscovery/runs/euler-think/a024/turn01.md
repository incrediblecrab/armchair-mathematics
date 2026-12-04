```lean
set_option maxHeartbeats 800000 in
theorem local_euler_chord_pressure_balance
    {v : CircleCascade.X → ℝ → CircleCascade.X} {p : CircleCascade.X → ℝ → ℝ}
    {x y : ℝ → CircleCascade.X} {a b T : ℝ} (hab : a ≤ b) (hb : b < T) (β : ℝ)
    (hv : ∀ t ∈ uIcc a b, ∀ z : CircleCascade.X,
      DifferentiableAt ℝ (↿v) (z, t))
    (he : ∀ t ∈ uIcc a b, ∀ z : CircleCascade.X,
      deriv (v z ·) t + fderiv ℝ (v · t) z (v z t) = -gradient (p · t) z)
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (v (x t) t) t)
    (hy : ∀ t ∈ uIcc a b, HasDerivAt y (v (y t) t) t)
    (hg : ContinuousOn
      (fun t => gradient (p · t) (x t) - gradient (p · t) (y t)) (uIcc a b)) :
    let s := fun t : ℝ => T - t
    let Y := fun t => x t - y t
    let W := fun t => v (x t) t - v (y t) t
    let G := fun t => gradient (p · t) (x t) - gradient (p · t) (y t)
    let c := β * (β + 1)
    let w := fun t => Real.exp (Real.log (s t) * (2 * β))
    let F := fun t => w t * (c * ‖Y t‖ ^ 2 + s t ^ 2 * ‖W t‖ ^ 2)
    F b + (∫ t in a..b, 2 * (β + 1) * (w t / s t) *
        ‖s t • W t - β • Y t‖ ^ 2) =
      F a - ∫ t in a..b, 2 * w t *
        Inner.inner ℝ (W t) (s t ^ 2 • G t + c • Y t) := by
  intro s Y W G c w F
  have material {q : ℝ → CircleCascade.X} {t : ℝ} (ht : t ∈ uIcc a b)
      (hq : HasDerivAt q (v (q t) t) t) :
      HasDerivAt (fun u => v (q u) u) (-gradient (p · t) (q t)) t := by
    let V : CircleCascade.X × ℝ → CircleCascade.X := fun z => v z.1 z.2
    let L := fderiv ℝ V (q t, t)
    have hd : DifferentiableAt ℝ V (q t, t) := hv t ht (q t)
    have chain (k : ℝ → CircleCascade.X × ℝ) (d : CircleCascade.X × ℝ)
        (hk : k t = (q t, t)) (dk : HasDerivAt k d t) :
        HasDerivAt (V ∘ k) (L d) t := by
      have hL : HasFDerivAt V L (k t) := by rw [hk]; exact hd.hasFDerivAt
      exact hL.comp_hasDerivAt t dk
    have path : HasDerivAt (fun u => v (q u) u) (L (v (q t) t, 1)) t :=
      chain (fun u => (q u, u)) _ rfl (hq.prodMk (hasDerivAt_id t))
    have time : HasDerivAt (v (q t) ·) (L (0, 1)) t :=
      chain (fun u => (q t, u)) _ rfl
        ((hasDerivAt_const t (q t)).prodMk (hasDerivAt_id t))
    have slice : HasFDerivAt (fun z : CircleCascade.X => (z, t))
        ((ContinuousLinearMap.id ℝ CircleCascade.X).prod (0 : CircleCascade.X →L[ℝ] ℝ))
        (q t) := (hasFDerivAt_id (q t)).prodMk (hasFDerivAt_const t (q t))
    have space : fderiv ℝ (v · t) (q t) (v (q t) t) = L (v (q t) t, 0) :=
      DFunLike.congr_fun (hd.hasFDerivAt.comp (q t) slice).fderiv (v (q t) t)
    have eqn := he t ht (q t)
    rw [time.deriv, space] at eqn
    have splitL : L (v (q t) t, 1) = L (0, 1) + L (v (q t) t, 0) := by
      rw [← map_add]
      simp
    rwa [splitL, eqn] at path
  have pos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < s t := by
    rw [uIcc_of_le hab] at ht
    exact sub_pos.mpr (ht.2.trans_lt hb)
  have ds (t : ℝ) : HasDerivAt s (-1) t := by
    convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1 <;>
      first | rfl | norm_num [Pi.sub_def, id]
  have dw (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt w (-(2 * β) * (w t / s t)) t := by
    convert (((ds t).log (pos t ht).ne').mul_const (2 * β)).exp using 1 <;>
      first | rfl | (dsimp only [w]; ring)
  have dY (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt Y (W t) t :=
    (hx t ht).sub (hy t ht)
  have dW (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt W (-G t) t := by
    convert (material ht (hx t ht)).sub (material ht (hy t ht)) using 1 <;>
      first | rfl | (dsimp only [G]; abel)
  let H := fun t => 2 * w t * Inner.inner ℝ (W t) (s t ^ 2 • G t + c • Y t)
  let D := fun t => 2 * (β + 1) * (w t / s t) * ‖s t • W t - β • Y t‖ ^ 2
  have square (t : ℝ) : ‖s t • W t - β • Y t‖ ^ 2 =
      s t ^ 2 * ‖W t‖ ^ 2 - 2 * s t * β * Inner.inner ℝ (W t) (Y t) +
        β ^ 2 * ‖Y t‖ ^ 2 := by
    calc
      _ = Inner.inner ℝ (s t • W t - β • Y t) (s t • W t - β • Y t) :=
        (real_inner_self_eq_norm_sq _).symm
      _ = _ := by
        simp only [inner_sub_left, inner_sub_right, real_inner_smul_left,
          real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (Y t) (W t)]
        ring
  have df (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt F (-H t - D t) t := by
    have h := (dw t ht).mul (((dY t ht).norm_sq.const_mul c).add
      (((ds t).pow 2).mul (dW t ht).norm_sq))
    convert h using 1 <;> first | rfl | (
      simp only [H, D, square t, inner_add_right, real_inner_smul_right,
        inner_neg_right, inner_neg_left, real_inner_comm (Y t) (W t),
        real_inner_comm (G t) (W t), Pi.mul_apply, Pi.add_apply, Pi.pow_apply,
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      dsimp only [c]
      field_simp [(pos t ht).ne'] <;> ring)
  have cs : ContinuousOn s (uIcc a b) :=
    fun t _ => (ds t).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc a b) :=
    fun t ht => (dw t ht).continuousAt.continuousWithinAt
  have cY : ContinuousOn Y (uIcc a b) :=
    fun t ht => (dY t ht).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (uIcc a b) :=
    fun t ht => (dW t ht).continuousAt.continuousWithinAt
  have cG : ContinuousOn G (uIcc a b) := hg
  have iH : IntervalIntegrable H volume a b :=
    ((continuousOn_const.mul cw).mul
      (cW.inner (((cs.pow 2).smul cG).add (continuousOn_const.smul cY)))).intervalIntegrable
  have iD : IntervalIntegrable D volume a b :=
    ((continuousOn_const.mul (cw.div cs (fun t ht => (pos t ht).ne'))).mul
      (((cs.smul cW).sub (continuousOn_const.smul cY)).norm.pow 2)).intervalIntegrable
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt df (iH.neg.sub iD)
  rw [intervalIntegral.integral_sub iH.neg iD, intervalIntegral.integral_neg] at h
  change F b + (∫ t in a..b, D t) = F a - ∫ t in a..b, H t
  linarith only [h]
```
