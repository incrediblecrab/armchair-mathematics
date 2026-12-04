```lean
set_option maxHeartbeats 2000000 in
private theorem chord_weighted_derivative
    (Y W G : ℝ → CircleCascade.X) (s w : ℝ → ℝ) (t β : ℝ)
    (hp : 0 < s t) (hs : HasDerivAt s (-1) t)
    (hw : HasDerivAt w (-(2 * β) * (w t / s t)) t)
    (hY : HasDerivAt Y (W t) t) (hW : HasDerivAt W (-G t) t) :
    HasDerivAt
      (fun u => w u * (β * (β + 1) * ‖Y u‖ ^ 2 + s u ^ 2 * ‖W u‖ ^ 2))
      (-(2 * w t * Inner.inner ℝ (W t)
          (s t ^ 2 • G t + (β * (β + 1)) • Y t)) -
        2 * (β + 1) * (w t / s t) * ‖s t • W t - β • Y t‖ ^ 2) t := by
  have square : ‖s t • W t - β • Y t‖ ^ 2 =
      s t ^ 2 * ‖W t‖ ^ 2 - 2 * s t * β * Inner.inner ℝ (W t) (Y t) +
        β ^ 2 * ‖Y t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq (s t • W t - β • Y t)]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (Y t) (W t)]
    simp only [real_inner_self_eq_norm_sq]
    ring
  have raw := hw.mul ((hY.norm_sq.const_mul (β * (β + 1))).add
    ((hs.pow 2).mul hW.norm_sq))
  convert raw using 1 <;> first | rfl | (
    simp only [square, inner_add_right, real_inner_smul_right, inner_neg_right,
      real_inner_comm (Y t) (W t), real_inner_comm (G t) (W t),
      Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [hp.ne'] <;> ring)

set_option maxHeartbeats 2000000 in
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
    have hL : HasFDerivAt V L (q t, t) := hd.hasFDerivAt
    have hspace := (hL.comp (q t) slice).fderiv
    have space : fderiv ℝ (v · t) (q t) (v (q t) t) = L (v (q t) t, 0) :=
      DFunLike.congr_fun hspace (v (q t) t)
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
  have df (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt F (-H t - D t) t :=
    chord_weighted_derivative Y W G s w t β (pos t ht) (ds t) (dw t ht)
      (dY t ht) (dW t ht)
  have cs : ContinuousOn s (uIcc a b) :=
    fun t _ => (ds t).continuousAt.continuousWithinAt
  have cw : ContinuousOn w (uIcc a b) :=
    fun t ht => (dw t ht).continuousAt.continuousWithinAt
  have cY : ContinuousOn Y (uIcc a b) :=
    fun t ht => (dY t ht).continuousAt.continuousWithinAt
  have cW : ContinuousOn W (uIcc a b) :=
    fun t ht => (dW t ht).continuousAt.continuousWithinAt
  have cG : ContinuousOn G (uIcc a b) := hg
  have cc : ContinuousOn (fun _ : ℝ => c) (uIcc a b) := continuousOn_const
  have cb : ContinuousOn (fun _ : ℝ => β) (uIcc a b) := continuousOn_const
  have cR : ContinuousOn (fun t => s t ^ 2 • G t + c • Y t) (uIcc a b) :=
    ((cs.pow 2).smul cG).add (cc.smul cY)
  have cZ : ContinuousOn (fun t => s t • W t - β • Y t) (uIcc a b) :=
    (cs.smul cW).sub (cb.smul cY)
  have cH : ContinuousOn H (uIcc a b) :=
    (continuousOn_const.mul cw).mul (cW.inner cR)
  have cD : ContinuousOn D (uIcc a b) :=
    (continuousOn_const.mul (cw.div cs (fun t ht => (pos t ht).ne'))).mul (cZ.norm.pow 2)
  have iH := cH.intervalIntegrable (μ := volume)
  have iD := cD.intervalIntegrable (μ := volume)
  have iNegH : IntervalIntegrable (fun t => -H t) volume a b := iH.neg
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt df (iNegH.sub iD)
  have hsplit : (∫ t in a..b, -H t - D t) =
      (∫ t in a..b, -H t) - (∫ t in a..b, D t) :=
    intervalIntegral.integral_sub iNegH iD
  rw [hsplit, intervalIntegral.integral_neg] at h
  change F b + (∫ t in a..b, D t) = F a - ∫ t in a..b, H t
  linarith only [h]

set_option maxHeartbeats 2000000 in
theorem euler_chord_common_majorant
    {ι : Type*} (X : ι → ℝ → CircleCascade.X)
    {v : CircleCascade.X → ℝ → CircleCascade.X} {p : CircleCascade.X → ℝ → ℝ}
    {a T β A : ℝ} (hβ : 0 < β) (hsubcrit : β < 1) (hA : 0 ≤ A)
    (hv : ∀ t ∈ Ico a T, ∀ z : CircleCascade.X, DifferentiableAt ℝ (↿v) (z, t))
    (he : ∀ t ∈ Ico a T, ∀ z : CircleCascade.X,
      deriv (v z ·) t + fderiv ℝ (v · t) z (v z t) = -gradient (p · t) z)
    (hx : ∀ i t, t ∈ Ico a T → HasDerivAt (X i) (v (X i t) t) t)
    (hg : ∀ i j, ContinuousOn
      (fun t => gradient (p · t) (X i t) - gradient (p · t) (X j t)) (Ico a T)) :
    let s := fun t : ℝ => T - t
    let c := β * (β + 1)
    let w := fun t => Real.exp (Real.log (s t) * (2 * β))
    let Y := fun i j t => X i t - X j t
    let W := fun i j t => v (X i t) t - v (X j t) t
    let G := fun i j t => gradient (p · t) (X i t) - gradient (p · t) (X j t)
    let F := fun i j t => w t * (c * ‖Y i j t‖ ^ 2 + s t ^ 2 * ‖W i j t‖ ^ 2)
    let M := fun t => A * Real.exp (Real.log (s t) * (-β))
    (∀ i j, ∀ b ∈ Ico a T, F i j a -
        (∫ t in a..b, 2 * w t * Inner.inner ℝ (W i j t)
          (s t ^ 2 • G i j t + c • Y i j t)) ≤ c * A ^ 2 * ‖Y i j a‖ ^ 2) →
      (∀ b ∈ Ico a T, ∀ i j, ‖Y i j b‖ ≤ M b * ‖Y i j a‖) ∧
      (∀ b ∈ Ico a T, (∫ t in a..b, M t) ≤ s a * M a / (1 - β)) := by
  intro s c w Y W G F M hwork
  have sub {b : ℝ} (hb : b ∈ Ico a T) : uIcc a b ⊆ Ico a T := by
    rw [uIcc_of_le hb.1]
    exact fun t ht => ⟨ht.1, ht.2.trans_lt hb.2⟩
  have nn (t : ℝ) : 0 ≤ M t := mul_nonneg hA (Real.exp_pos _).le
  constructor
  · intro b hb i j
    have bal := local_euler_chord_pressure_balance
      (v := v) (p := p) (x := X i) (y := X j) hb.1 hb.2 β
      (fun t ht => hv t (sub hb ht)) (fun t ht => he t (sub hb ht))
      (fun t ht => hx i t (sub hb ht)) (fun t ht => hx j t (sub hb ht))
      ((hg i j).mono (sub hb))
    let H := fun t => 2 * w t * Inner.inner ℝ (W i j t) (s t ^ 2 • G i j t + c • Y i j t)
    let D := fun t => 2 * (β + 1) * (w t / s t) * ‖s t • W i j t - β • Y i j t‖ ^ 2
    change F i j b + (∫ t in a..b, D t) = F i j a - (∫ t in a..b, H t) at bal
    have dn : 0 ≤ ∫ t in a..b, D t := by
      apply intervalIntegral.integral_nonneg hb.1
      intro t ht
      have hs : 0 < s t := sub_pos.mpr (ht.2.trans_lt hb.2)
      have hw : 0 < w t := Real.exp_pos _
      dsimp only [D]
      positivity
    have hwk := hwork i j b hb
    change F i j a - (∫ t in a..b, H t) ≤ c * A ^ 2 * ‖Y i j a‖ ^ 2 at hwk
    have up : F i j b ≤ c * A ^ 2 * ‖Y i j a‖ ^ 2 := by linarith only [bal, dn, hwk]
    have hc : 0 < c := mul_pos hβ (by linarith)
    have wb : 0 < w b := Real.exp_pos _
    have lo : w b * (c * ‖Y i j b‖ ^ 2) ≤ F i j b :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (sq_nonneg (s b)) (sq_nonneg ‖W i j b‖))) wb.le
    let k := Real.exp (Real.log (s b) * (-β))
    have inv : k ^ 2 * w b = 1 := by
      dsimp only [k, w]
      rw [pow_two, ← Real.exp_add, ← Real.exp_add,
        show Real.log (s b) * -β + Real.log (s b) * -β + Real.log (s b) * (2 * β) = 0
          from by ring, Real.exp_zero]
    have hsq : c * ‖Y i j b‖ ^ 2 ≤ c * (M b * ‖Y i j a‖) ^ 2 := by
      calc
        _ = (k ^ 2 * w b) * (c * ‖Y i j b‖ ^ 2) := by rw [inv, one_mul]
        _ = k ^ 2 * (w b * (c * ‖Y i j b‖ ^ 2)) := by ring
        _ ≤ k ^ 2 * (c * A ^ 2 * ‖Y i j a‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (lo.trans up) (sq_nonneg k)
        _ = _ := by change _ = c * ((A * k) * ‖Y i j a‖) ^ 2; ring
    have hn := mul_nonneg (nn b) (norm_nonneg (Y i j a))
    by_contra! hbad
    have hsum : 0 < ‖Y i j b‖ + M b * ‖Y i j a‖ := by linarith only [hn, hbad]
    have hh : (M b * ‖Y i j a‖) ^ 2 < ‖Y i j b‖ ^ 2 := by
      nlinarith only [mul_pos (sub_pos.mpr hbad) hsum]
    exact (not_lt_of_ge hsq) (mul_lt_mul_of_pos_left hh hc)
  · intro b hb
    let B := fun t => -(s t * M t) / (1 - β)
    have ds (t : ℝ) : HasDerivAt s (-1) t := by
      convert (hasDerivAt_const t T).sub (hasDerivAt_id t) using 1 <;>
        first | rfl | norm_num [Pi.sub_def, id]
    have dM (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt M (M t * β / s t) t := by
      have hp : 0 < s t := sub_pos.mpr (sub hb ht).2
      convert ((((ds t).log hp.ne').mul_const (-β)).exp.const_mul A) using 1 <;>
        first | rfl | (dsimp only [M]; ring)
    have dB (t : ℝ) (ht : t ∈ uIcc a b) : HasDerivAt B (M t) t := by
      have hp : 0 < s t := sub_pos.mpr (sub hb ht).2
      convert ((ds t).mul (dM t ht)).neg.div_const (1 - β) using 1 <;>
        first | rfl | (field_simp [hp.ne', (sub_pos.mpr hsubcrit).ne'] <;> ring)
    have cm : ContinuousOn M (uIcc a b) :=
      fun t ht => (dM t ht).continuousAt.continuousWithinAt
    have hend : 0 ≤ s b * M b / (1 - β) :=
      div_nonneg (mul_nonneg (sub_nonneg.mpr hb.2.le) (nn b)) (sub_nonneg.mpr hsubcrit.le)
    calc
      (∫ t in a..b, M t) = B b - B a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt dB cm.intervalIntegrable
      _ = s a * M a / (1 - β) - s b * M b / (1 - β) := by
        simp only [B, div_eq_mul_inv]
        ring
      _ ≤ s a * M a / (1 - β) := sub_le_self _ hend
```
