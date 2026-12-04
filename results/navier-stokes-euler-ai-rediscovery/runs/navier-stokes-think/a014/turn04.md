```lean
open Set Filter
open scoped Topology

-- Even with prescribed initial energy and enstrophy and exact energy dissipation,
-- the scalar inequalities allow blowup at every time in the interval below.
set_option maxHeartbeats 1500000 in
theorem scalar_blowup_at_each_time_in_enstrophy_gap
    {ν c T L Z₀ : ℝ} (hν : 0 < ν) (hc : 0 < c) (hT : 0 < T)
    (hstart : 1 / Real.sqrt (2 * c * T) ≤ Z₀)
    (hbudget : ν / c * Real.sqrt (2 * c * T) < L) :
    ∃ E Z : ℝ → ℝ, E 0 = L ∧ Z 0 = Z₀ ∧ Continuous E ∧
      (∀ t ∈ Icc 0 T, 0 < E t ∧ E t ≤ L) ∧
      (∀ t ∈ Ico 0 T, 1 / Real.sqrt (2 * c * (T - t)) ≤ Z t ∧
        HasDerivAt E (-(ν * Z t)) t ∧
        ∃ z : ℝ, HasDerivAt Z z t ∧ z ≤ c * (Z t)^3) ∧
      Tendsto Z (𝓝[<] T) atTop := by
  let U (t : ℝ) := Real.sqrt (2 * c * (T - t))
  have hU0 : U 0 = Real.sqrt (2 * c * T) := by simp [U]
  have hUc : Continuous U := by dsimp only [U]; fun_prop
  have hUp (t : ℝ) (ht : t < T) : 0 < U t :=
    Real.sqrt_pos.2 (mul_pos (by positivity) (sub_pos.mpr ht))
  let d := Z₀ - 1 / U 0
  have hd : 0 ≤ d := sub_nonneg.mpr (by rwa [hU0])
  let J := L - ν / c * U 0
  have hJ : 0 < J := sub_pos.mpr (by rwa [hU0])
  let R := (1 + ν * d) / J
  have hR : 0 < R := by dsimp only [R]; positivity
  have hJR : J * R = 1 + ν * d := by
    dsimp only [R]
    field_simp [hJ.ne'] <;> ring
  have hcost : ν * d / R < J :=
    (div_lt_iff₀ hR).2 (by linarith only [hJR])
  have hcost₀ : 0 ≤ ν * d / R := div_nonneg (mul_nonneg hν.le hd) hR.le
  let H := J - ν * d / R
  have hH : 0 < H := sub_pos.mpr hcost
  let b (t : ℝ) := Real.exp (-R * t)
  have hb0 : b 0 = 1 := by simp [b]
  have hbc : Continuous b := by dsimp only [b]; fun_prop
  have hbp (t : ℝ) : 0 < b t := Real.exp_pos _
  -- The decaying term sets Z(0) without spending the remaining energy budget.
  let Z (t : ℝ) := 1 / U t + d * b t
  let E (t : ℝ) := H + ν / c * U t + ν * d / R * b t
  have hmajor (t : ℝ) : 1 / U t ≤ Z t :=
    le_add_of_nonneg_right (mul_nonneg hd (hbp t).le)
  have hE0 : E 0 = L := by simp only [E, H, J, hb0, mul_one] <;> ring
  have hZ0 : Z 0 = Z₀ := by simp only [Z, d, hb0, mul_one] <;> ring
  have hEc : Continuous E :=
    (continuous_const.add (continuous_const.mul hUc)).add (continuous_const.mul hbc)
  refine ⟨E, Z, hE0, hZ0, hEc, ?_, ?_, ?_⟩
  · intro t ht
    have hUt : U t ≤ U 0 := by
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left (by linarith only [ht.1]) (by positivity)
    have hbt : b t ≤ b 0 := by
      rw [hb0]
      calc
        b t ≤ Real.exp 0 :=
          Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) ht.1)
        _ = 1 := Real.exp_zero
    constructor
    · exact add_pos_of_pos_of_nonneg
        (add_pos_of_pos_of_nonneg hH (mul_nonneg (div_nonneg hν.le hc.le) (Real.sqrt_nonneg _)))
        (mul_nonneg hcost₀ (hbp t).le)
    · calc
        E t ≤ E 0 := add_le_add
          (add_le_add_left (mul_le_mul_of_nonneg_left hUt (div_nonneg hν.le hc.le)) H)
          (mul_le_mul_of_nonneg_left hbt hcost₀)
        _ = L := hE0
  · intro t ht
    have ha : 0 < 2 * c * (T - t) := mul_pos (by positivity) (sub_pos.mpr ht.2)
    have hn := (hUp t ht.2).ne'
    have dU : HasDerivAt U (-(c / U t)) t := by
      have dl : HasDerivAt (fun s : ℝ => 2 * c * (T - s)) (-(2 * c)) t := by
        have h := (hasDerivAt_const t (2 * c)).mul
          ((hasDerivAt_const t T).sub (hasDerivAt_id t))
        change HasDerivAt (fun s : ℝ => 2 * c * (T - s)) _ t at h
        convert h using 1 <;> simp <;> ring
      have h := (Real.hasDerivAt_sqrt (by first | exact ha.ne' | exact ha)).comp t dl
      change HasDerivAt U _ t at h
      have hn' : Real.sqrt (2 * c * (T - t)) ≠ 0 := hn
      convert h using 1 <;> first | rfl |
        (dsimp only [U]; field_simp [hn'] <;> ring)
    have db : HasDerivAt b (-R * b t) t := by
      have dl : HasDerivAt (fun s : ℝ => -R * s) (-R) t := by
        have h := (hasDerivAt_const t (-R)).mul (hasDerivAt_id t)
        change HasDerivAt (fun s : ℝ => -R * s) _ t at h
        convert h using 1 <;> simp <;> ring
      have h := (Real.hasDerivAt_exp (-R * t)).comp t dl
      change HasDerivAt b _ t at h
      convert h using 1 <;> first | rfl | (dsimp only [b]; ring)
    have di : HasDerivAt (fun s => 1 / U s) (c * (1 / U t)^3) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).div dU hn
      convert h using 1 <;> first | rfl | (field_simp [hn] <;> ring)
    refine ⟨hmajor t, ?_, c * (1 / U t)^3 + d * (-R * b t), ?_, ?_⟩
    · have h := ((hasDerivAt_const t H).add ((hasDerivAt_const t (ν / c)).mul dU)).add
          ((hasDerivAt_const t (ν * d / R)).mul db)
      change HasDerivAt E _ t at h
      convert h using 1 <;> first | rfl |
        (dsimp only [Z]; field_simp [hc.ne', hR.ne', hn] <;> ring)
    · have h := di.add ((hasDerivAt_const t d).mul db)
      change HasDerivAt Z _ t at h
      convert h using 1 <;> ring
    · have hneg : d * (-R * b t) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hd
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hR.le) (hbp t).le)
      exact (add_le_of_nonpos_right hneg).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (div_nonneg zero_le_one (hUp t ht.2).le) (hmajor t) 3) hc.le)
  · refine tendsto_atTop.2 fun K => ?_
    have hlim : Tendsto U (𝓝[<] T) (𝓝 (U T)) := hUc.continuousAt.continuousWithinAt
    rw [show U T = 0 by simp [U]] at hlim
    have hK : 0 < |K| + 1 := by positivity
    have hs : ∀ᶠ t in 𝓝[<] T, U t < 1 / (|K| + 1) :=
      hlim.eventually (gt_mem_nhds (one_div_pos.mpr hK))
    have hl : ∀ᶠ t in 𝓝[<] T, t ∈ Iio T := self_mem_nhdsWithin
    filter_upwards [hs, hl] with t hsmall ht
    calc
      K ≤ |K| + 1 := by linarith [le_abs_self K]
      _ ≤ 1 / U t := (le_div_iff₀ (hUp t ht)).2 (by
        simpa only [mul_comm] using ((lt_div_iff₀ hK).mp hsmall).le)
      _ ≤ Z t := hmajor t
```
