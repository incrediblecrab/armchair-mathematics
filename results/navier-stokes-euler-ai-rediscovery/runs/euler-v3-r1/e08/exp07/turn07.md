```lean
namespace EquatorialDisk

theorem strain_moments {s ds d : ℝ → ℝ} {R : ℝ}
    (hs : ∀ q ∈ uIcc 0 R, HasDerivAt s (ds q) q)
    (hd : ∀ q ∈ uIcc 0 R, d q = -2 * s q - q * ds q)
    (cd : ContinuousOn d (uIcc 0 R)) (cs : ContinuousOn ds (uIcc 0 R)) :
    (∫ q in 0..R, q * d q) = -(R ^ 2 * s R) ∧
    (∫ q in 0..R, q * d q ^ 2) =
      2 * R ^ 2 * s R ^ 2 + ∫ q in 0..R, q ^ 3 * ds q ^ 2 := by
  have h₁ (q : ℝ) (hq : q ∈ uIcc 0 R) :
      HasDerivAt (fun x => -(x ^ 2 * s x)) (q * d q) q := by
    convert (((hasDerivAt_id q).pow 2).mul (hs q hq)).neg using 1 <;>
      first | rfl | (simp only [Pi.pow_apply, id_eq, hd q hq, Nat.cast_ofNat,
        Nat.reduceSub, pow_one]; ring)
  have h₂ (q : ℝ) (hq : q ∈ uIcc 0 R) :
      HasDerivAt (fun x => 2 * (x ^ 2 * s x ^ 2))
        (q * d q ^ 2 - q ^ 3 * ds q ^ 2) q := by
    convert ((((hasDerivAt_id q).pow 2).mul ((hs q hq).pow 2)).const_mul 2) using 1 <;>
      first | rfl | (simp only [Pi.pow_apply, id_eq, hd q hq, Nat.cast_ofNat,
        Nat.reduceSub, pow_one]; ring)
  have c₁ : ContinuousOn (fun q => q * d q ^ 2) (uIcc 0 R) :=
    continuousOn_id.mul (cd.pow 2)
  have c₂ : ContinuousOn (fun q => q ^ 3 * ds q ^ 2) (uIcc 0 R) :=
    (continuousOn_id.pow 3).mul (cs.pow 2)
  constructor
  · simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt h₁
      (continuousOn_id.mul cd).intervalIntegrable
  · have he := intervalIntegral.integral_eq_sub_of_hasDerivAt h₂ (c₁.sub c₂).intervalIntegrable
    rw [intervalIntegral.integral_sub c₁.intervalIntegrable c₂.intervalIntegrable] at he
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, mul_zero, sub_zero] at he
    linarith only [he]

theorem annular_shear_cost {s ds : ℝ → ℝ} {ρ R : ℝ} (hρ : 0 < ρ) (hlt : ρ < R)
    (hs : ∀ q ∈ uIcc ρ R, HasDerivAt s (ds q) q)
    (cs : ContinuousOn ds (uIcc ρ R)) :
    2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) ^ 2 ≤
      (R ^ 2 - ρ ^ 2) * ∫ q in ρ..R, q ^ 3 * ds q ^ 2 := by
  have hR := hρ.trans hlt
  have hΔ : 0 < R ^ 2 - ρ ^ 2 := by nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos hR hρ)]
  let K := 2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) / (R ^ 2 - ρ ^ 2)
  let F := fun q : ℝ => (2 * K) * s q + (K ^ 2 / 2) / q ^ 2
  have hp (q : ℝ) (hq : q ∈ uIcc ρ R) : 0 < q := by
    rw [uIcc_of_le hlt.le] at hq
    exact hρ.trans_le hq.1
  have hF (q : ℝ) (hq : q ∈ uIcc ρ R) :
      HasDerivAt F (2 * K * ds q - K ^ 2 / q ^ 3) q := by
    convert ((hs q hq).const_mul (2 * K)).add
      ((hasDerivAt_const q (K ^ 2 / 2)).div ((hasDerivAt_id q).pow 2)
        (pow_ne_zero 2 (hp q hq).ne')) using 1 <;>
      first | rfl | (simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub,
        pow_one, zero_mul, zero_sub] <;> field_simp [(hp q hq).ne'] <;> ring)
  have cF : ContinuousOn (fun q => 2 * K * ds q - K ^ 2 / q ^ 3) (uIcc ρ R) :=
    (continuousOn_const.mul cs).sub (continuousOn_const.div (continuousOn_id.pow 3)
      (fun q hq => pow_ne_zero 3 (hp q hq).ne'))
  have cS : ContinuousOn (fun q => q ^ 3 * ds q ^ 2) (uIcc ρ R) :=
    (continuousOn_id.pow 3).mul (cs.pow 2)
  have hi : (∫ q in ρ..R, 2 * K * ds q - K ^ 2 / q ^ 3) ≤
      ∫ q in ρ..R, q ^ 3 * ds q ^ 2 := by
    apply intervalIntegral.integral_mono_on hlt.le cF.intervalIntegrable cS.intervalIntegrable
    intro q hq
    have hq₀ := hρ.trans_le hq.1
    apply sub_nonneg.mp
    calc
      0 ≤ q ^ 3 * (ds q - K / q ^ 3) ^ 2 := by positivity
      _ = _ := by field_simp [hq₀.ne'] <;> ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF cF.intervalIntegrable] at hi
  calc
    2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) ^ 2 =
        (R ^ 2 - ρ ^ 2) * (F R - F ρ) := by
      dsimp only [F, K]
      field_simp [hρ.ne', hR.ne', hΔ.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi hΔ.le

theorem nested_rim_rate_bound {s ds : ℝ → ℝ} {ρ R : ℝ}
    (hρ : 0 < ρ) (hlt : ρ < R)
    (hs : ∀ q ∈ uIcc 0 R, HasDerivAt s (ds q) q)
    (cs : ContinuousOn ds (uIcc 0 R)) :
    4 * (ρ / R * (s ρ - s R)) ^ 2 ≤
      (1 - (ρ / R) ^ 2) * (2 / R ^ 2 * ∫ q in 0..R, q ^ 3 * ds q ^ 2) := by
  have hR := hρ.trans hlt
  have hL : uIcc 0 ρ ⊆ uIcc 0 R := by
    rw [uIcc_of_le hρ.le, uIcc_of_le hR.le]
    exact Icc_subset_Icc le_rfl hlt.le
  have hU : uIcc ρ R ⊆ uIcc 0 R := by
    rw [uIcc_of_le hlt.le, uIcc_of_le hR.le]
    exact Icc_subset_Icc hρ.le le_rfl
  let e := fun q : ℝ => q ^ 3 * ds q ^ 2
  have ce : ContinuousOn e (uIcc 0 R) := (continuousOn_id.pow 3).mul (cs.pow 2)
  have hsum : (∫ q in 0..ρ, e q) + (∫ q in ρ..R, e q) = ∫ q in 0..R, e q :=
    intervalIntegral.integral_add_adjacent_intervals
      (ce.mono hL).intervalIntegrable (ce.mono hU).intervalIntegrable
  have h₀ : 0 ≤ ∫ q in 0..ρ, e q := by
    apply intervalIntegral.integral_nonneg hρ.le
    intro q hq
    exact mul_nonneg (pow_nonneg hq.1 3) (sq_nonneg _)
  have htot : (∫ q in ρ..R, e q) ≤ ∫ q in 0..R, e q := by linarith only [hsum, h₀]
  have hΔ : 0 ≤ R ^ 2 - ρ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hlt) (add_pos hR hρ)]
  have h := (annular_shear_cost hρ hlt (fun q hq => hs q (hU hq)) (cs.mono hU)).trans
    (mul_le_mul_of_nonneg_left htot hΔ)
  calc
    4 * (ρ / R * (s ρ - s R)) ^ 2 =
        (2 / R ^ 4) * (2 * ρ ^ 2 * R ^ 2 * (s R - s ρ) ^ 2) := by
      field_simp [hR.ne'] <;> ring
    _ ≤ (2 / R ^ 4) * ((R ^ 2 - ρ ^ 2) * ∫ q in 0..R, e q) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by dsimp only [e]; field_simp [hR.ne'] <;> ring

theorem angle_action {x w V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (w t) t)
    (hr : ∀ t ∈ uIcc a b, 0 < x t ∧ x t < 1)
    (cw : ContinuousOn w (uIcc a b)) (cV : ContinuousOn V (uIcc a b))
    (hcost : ∀ t ∈ Icc a b, 4 * w t ^ 2 ≤ (1 - x t ^ 2) * V t) :
    4 * (Real.arcsin (x b) - Real.arcsin (x a)) ^ 2 ≤
      (b - a) * ∫ t in a..b, V t := by
  have hp (t : ℝ) (ht : t ∈ uIcc a b) : 0 < 1 - x t ^ 2 := by
    obtain ⟨h₀, h₁⟩ := hr t ht
    nlinarith only [mul_pos (sub_pos.mpr h₁) (show 0 < 1 + x t by linarith)]
  let f := fun t => 1 / Real.sqrt (1 - x t ^ 2) * w t
  have cx : ContinuousOn x (uIcc a b) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  have cs : ContinuousOn (fun t => Real.sqrt (1 - x t ^ 2)) (uIcc a b) :=
    Real.continuous_sqrt.comp_continuousOn (continuousOn_const.sub (cx.pow 2))
  have cf : ContinuousOn f (uIcc a b) :=
    (continuousOn_const.div cs (fun t ht => (Real.sqrt_pos.mpr (hp t ht)).ne')).mul cw
  have hf (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun y => Real.arcsin (x y)) (f t) t := by
    obtain ⟨h₀, h₁⟩ := hr t ht
    exact (Real.hasDerivAt_arcsin (by linarith : x t ≠ -1) h₁.ne).comp t (hx t ht)
  have ha := VortexTube.projected_time_action hab cf
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hf cf.intervalIntegrable] at ha
  have hi : (∫ t in a..b, 4 * f t ^ 2) ≤ ∫ t in a..b, V t := by
    apply intervalIntegral.integral_mono_on hab.le
      (continuousOn_const.mul (cf.pow 2)).intervalIntegrable cV.intervalIntegrable
    intro t ht
    have ht' : t ∈ uIcc a b := by simpa only [uIcc_of_le hab.le] using ht
    calc
      4 * f t ^ 2 = (4 * w t ^ 2) / (1 - x t ^ 2) := by
        dsimp only [f]
        rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (hp t ht').le]
        ring
      _ ≤ V t := (div_le_iff₀ (hp t ht')).2 (by rw [mul_comm (V t)]; exact hcost t ht)
  rw [intervalIntegral.integral_const_mul] at hi
  calc
    _ ≤ 4 * ((b - a) * ∫ t in a..b, f t ^ 2) :=
      mul_le_mul_of_nonneg_left ha (by norm_num)
    _ = (b - a) * (4 * ∫ t in a..b, f t ^ 2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hab.le)

theorem pressure_cost_of_slip {j k H V : ℝ → ℝ} {a b m θ : ℝ} (hab : a < b)
    (hm : 0 ≤ m) (cj : ContinuousOn j (uIcc a b))
    (cH : ContinuousOn H (uIcc a b)) (cV : ContinuousOn V (uIcc a b))
    (hk : ∀ t ∈ uIcc a b, HasDerivAt k (-(j t) * (H t + 2 * V t)) t)
    (hmin : ∀ t ∈ Icc a b, m ≤ j t * k t)
    (hV : ∀ t ∈ Icc a b, 0 ≤ V t)
    (hslip : 4 * θ ^ 2 ≤ (b - a) * ∫ t in a..b, V t) :
    k b ^ 2 - k a ^ 2 + 16 * m * θ ^ 2 / (b - a) ≤
      ∫ t in a..b, -2 * j t * k t * H t := by
  have ck : ContinuousOn k (uIcc a b) :=
    fun t ht => (hk t ht).continuousAt.continuousWithinAt
  let A := fun t => -2 * j t * k t * (H t + 2 * V t)
  have cA : ContinuousOn A (uIcc a b) :=
    ((continuousOn_const.mul cj).mul ck).mul (cH.add (continuousOn_const.mul cV))
  have cL : ContinuousOn (fun t => (4 * m) * V t) (uIcc a b) :=
    continuousOn_const.mul cV
  have hd (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun y => k y ^ 2) (A t) t := by
    convert (hk t ht).pow 2 using 1 <;> first | rfl | (dsimp [A]; ring)
  have pay : (∫ t in a..b, A t + (4 * m) * V t) ≤
      ∫ t in a..b, -2 * j t * k t * H t := by
    apply intervalIntegral.integral_mono_on hab.le (cA.add cL).intervalIntegrable
      (((continuousOn_const.mul cj).mul ck).mul cH).intervalIntegrable
    intro t ht
    dsimp only [A]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hmin t ht)) (hV t ht)]
  rw [intervalIntegral.integral_add cA.intervalIntegrable cL.intervalIntegrable,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd cA.intervalIntegrable] at pay
  have hterm : 16 * m * θ ^ 2 / (b - a) ≤ (4 * m) * ∫ t in a..b, V t := by
    apply (div_le_iff₀ (sub_pos.mpr hab)).2
    nlinarith only [mul_le_mul_of_nonneg_left hslip (show 0 ≤ 4 * m by positivity)]
  exact (add_le_add_left hterm _).trans pay

end EquatorialDisk
```
