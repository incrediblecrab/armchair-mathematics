```lean
open MeasureTheory Set

noncomputable def detrendEndpoint (a d s : ℂ) (t : ℝ) : ℂ :=
  (-a * s) * (t : ℂ) ^ (-s - 1) - (d * (s + 1)) * (t : ℂ) ^ (-s)

theorem detrend_affine_integral (a d s : ℂ) {X Y : ℝ} (hX : 0 < X) (hXY : X ≤ Y) :
    (∫ t in X..Y, s * (s + 1) * (a + d * (t : ℂ)) * (t : ℂ) ^ (-s - 2)) =
      detrendEndpoint a d s Y - detrendEndpoint a d s X := by
  have pos (t : ℝ) (ht : t ∈ uIcc X Y) : 0 < t :=
    hX.trans_le (uIcc_of_le hXY ▸ ht).1
  have hd (t : ℝ) (ht : 0 < t) (v : ℂ) :
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ v) (v * (t : ℂ) ^ (v - 1)) t := by
    have H : HasDerivAt (fun z : ℂ => z ^ v) (v * (t : ℂ) ^ (v - 1)) (t : ℂ) := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (t : ℂ)).cpow_const (c := v) (Or.inl ht : (t : ℂ) ∈ Complex.slitPlane))
    exact H.comp_ofReal
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro t ht
    have ht' := pos t ht
    have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht'.ne'
    have hpow : (t : ℂ) ^ (-s - 1) = (t : ℂ) ^ (-s - 2) * (t : ℂ) := calc
      _ = (t : ℂ) ^ ((-s - 2) + 1) := by congr 1 <;> ring
      _ = _ := by rw [Complex.cpow_add, Complex.cpow_one] <;> assumption
    have H := ((hd t ht' (-s - 1)).const_mul (-a * s)).sub
      ((hd t ht' (-s)).const_mul (d * (s + 1)))
    have he :
        -a * s * ((-s - 1) * (t : ℂ) ^ (-s - 1 - 1)) -
          d * (s + 1) * (-s * (t : ℂ) ^ (-s - 1)) =
        s * (s + 1) * (a + d * (t : ℂ)) * (t : ℂ) ^ (-s - 2) := by
      rw [show -s - 1 - 1 = -s - 2 by ring, hpow]
      ring
    rw [he] at H
    exact H
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    exact ((continuousAt_const.mul
      (continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt))).mul
      (hd t (pos t ht) (-s - 2)).continuousAt).continuousWithinAt

noncomputable def detrendShift (b : ℝ) : ℂ :=
  2 * (Real.pi : ℂ) * Complex.I / (Real.log b : ℂ)

theorem detrend_endpoint_power_period {b : ℝ} (hb : 1 < b) (j : ℕ) (v : ℂ) :
    ((b ^ j : ℝ) : ℂ) ^ (v - detrendShift b) = ((b ^ j : ℝ) : ℂ) ^ v := by
  have hb0 : 0 < b := by linarith
  have h0 : ((b ^ j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (pow_pos hb0 j).ne'
  have hl : (Real.log b : ℂ) ≠ 0 := by exact_mod_cast (Real.log_pos hb).ne'
  have hlog : Complex.log ((b ^ j : ℝ) : ℂ) = (j : ℂ) * (Real.log b : ℂ) := by
    rw [← Complex.ofReal_log (pow_nonneg hb0.le j), Real.log_pow]
    push_cast
    ring
  have hphase : Complex.exp (Complex.log ((b ^ j : ℝ) : ℂ) * (-detrendShift b)) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨-(j : ℤ), ?_⟩
    rw [hlog]
    unfold detrendShift
    push_cast
    field_simp [hl] <;> ring
  simp only [Complex.cpow_def_of_ne_zero h0]
  rw [sub_eq_add_neg, mul_add, Complex.exp_add, hphase, mul_one]

theorem detrend_endpoint_second {b : ℝ} (hb : 1 < b) (j : ℕ) (a d s : ℂ) :
    detrendEndpoint a d (s + detrendShift b + detrendShift b) (b ^ j) -
    2 * detrendEndpoint a d (s + detrendShift b) (b ^ j) +
    detrendEndpoint a d s (b ^ j) = 0 := by
  let h := detrendShift b
  have per (v : ℂ) : ((b ^ j : ℝ) : ℂ) ^ (v - h) = ((b ^ j : ℝ) : ℂ) ^ v :=
    detrend_endpoint_power_period hb j v
  change detrendEndpoint a d (s + h + h) (b ^ j) -
    2 * detrendEndpoint a d (s + h) (b ^ j) + detrendEndpoint a d s (b ^ j) = 0
  unfold detrendEndpoint
  rw [show -(s+h+h)-1 = -s-1-h-h by ring, show -(s+h+h) = -s-h-h by ring,
    show -(s+h)-1 = -s-1-h by ring, show -(s+h) = -s-h by ring]
  simp only [per]
  ring

theorem detrend_affine_shell_second {b : ℝ} (hb : 1 < b) (j : ℕ) (a d s : ℂ) :
    let F := fun v : ℂ => ∫ t in (b^j)..(b^(j+1)),
      v * (v + 1) * (a + d * (t : ℂ)) * (t : ℂ) ^ (-v - 2)
    F (s + detrendShift b + detrendShift b) - 2 * F (s + detrendShift b) + F s = 0 := by
  have hX : 0 < b^j := pow_pos (by linarith) _
  have hXY : b^j ≤ b^(j+1) := by
    rw [pow_succ]
    exact le_mul_of_one_le_right hX.le hb.le
  dsimp only
  simp only [detrend_affine_integral a d _ hX hXY]
  linear_combination detrend_endpoint_second hb (j+1) a d s -
    detrend_endpoint_second hb j a d s
```
