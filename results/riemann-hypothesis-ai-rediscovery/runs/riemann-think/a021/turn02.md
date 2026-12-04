```lean
open Set Filter
open scoped Topology

set_option maxHeartbeats 1500000 in
theorem eta_pair_truncation_right {s : ℂ}
    (hs : 1 / 2 < s.re) (hi : 0 < s.im) (N : ℕ) :
    ‖(1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s -
      ∑ n ∈ Finset.range N,
        ((((2*n+1 : ℕ) : ℂ) ^ (-s)) - (((2*n+2 : ℕ) : ℂ) ^ (-s)))‖ ≤
      ‖s‖ * ∑' k : ℕ, ((↑(k+N+1) : ℝ) ^ (-(3/2) : ℝ)) := by
  let f (n : ℕ) (z : ℂ) := ((↑(n+1) : ℂ) ^ (-z))
  let d (n : ℕ) (z : ℂ) := f (2*n) z - f (2*n+1) z
  let a (n : ℕ) := (↑(n+1) : ℝ) ^ (-(3/2) : ℝ)
  let F (z : ℂ) := ∑' n, d n z
  let G (z : ℂ) := (1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z
  have ha : Summable a := by
    have h : Summable (fun n : ℕ => (n : ℝ) ^ (-(3/2) : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    have hshift := (summable_nat_add_iff 1).mpr h
    exact hshift
  have bound (z : ℂ) (hz : 1/2 < z.re) (n : ℕ) :
      ‖d n z‖ ≤ ‖z‖ * a n := by
    have hx : (0 : ℝ) < (↑(n+1) : ℝ) := by positivity
    have hxn : (↑(n+1) : ℝ) ≤ (↑(2*n+1) : ℝ) := by
      exact_mod_cast (show n+1 ≤ 2*n+1 by omega)
    have h := dyadic_cpow_step z (by linarith) hx hxn
    have h' : ‖d n z‖ ≤ ‖z‖ * (↑(n+1) : ℝ) ^ (-z.re-1) := by
      simpa [d, f, Nat.cast_add, Nat.cast_mul, add_assoc] using h
    exact h'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le
        (show (1 : ℝ) ≤ (↑(n+1) : ℝ) by exact_mod_cast Nat.succ_pos n)
        (by linarith : -z.re-1 ≤ -(3/2))) (norm_nonneg z))
  have hsum (z : ℂ) (hz : 1/2 < z.re) : Summable (fun n => d n z) :=
    (ha.mul_left ‖z‖).of_norm_bounded (bound z hz)
  have hdir (z : ℂ) (hz : 1 < z.re) : F z = G z := by
    have hreal : Summable (fun n : ℕ => (↑(n+1) : ℝ) ^ (-z.re)) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith))
    have hf : Summable (fun n => f n z) := by
      apply hreal.of_norm_bounded
      intro n
      apply le_of_eq
      simpa [f] using Complex.norm_cpow_eq_rpow_re_of_pos
        (show (0 : ℝ) < (↑(n+1) : ℝ) by positivity) (-z)
    have hζ : riemannZeta z = ∑' n, f n z := by
      first
      | simpa [f, Complex.cpow_neg, one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hz
      | have he : riemannZeta z = ∑' n : ℕ, 1 / (n : ℂ) ^ z := by
          first | exact zeta_eq_tsum_one_div_nat_cpow hz | exact?
        have hu : Summable (fun n : ℕ => (n : ℂ) ^ (-z)) :=
          (summable_nat_add_iff 1).mp hf
        have hne : z ≠ 0 := by rintro rfl; norm_num at hz
        rw [he]
        simpa [f, Complex.cpow_neg, one_div, hne] using
          (hu.sum_add_tsum_nat_add 1).symm
    let t := (2 : ℂ) ^ (-z)
    have hex (m : ℕ) (hm : m ≠ 0) :
        (m : ℂ) ^ (-z) = Complex.exp ((↑(Real.log (m : ℝ)) : ℂ) * (-z)) := by
      rw [Complex.ofReal_log (Nat.cast_nonneg (α := ℝ) m)]
      simpa using Complex.cpow_def_of_ne_zero (by exact_mod_cast hm : (m : ℂ) ≠ 0) (-z)
    have hpair (n : ℕ) : f (2*n+1) z = t * f n z := by
      change ((↑(2*n+1+1) : ℂ) ^ (-z)) =
        ((↑(2 : ℕ) : ℂ) ^ (-z)) * ((↑(n+1) : ℂ) ^ (-z))
      rw [show 2*n+1+1 = 2*(n+1) by omega, hex _ (by positivity),
        hex 2 (by decide), hex (n+1) (by omega), Nat.cast_mul,
        Real.log_mul (by norm_num) (by positivity), Complex.ofReal_add,
        add_mul, Complex.exp_add]
    have hfinite (k : ℕ) :
        (∑ j ∈ Finset.range k, d j z) =
          (∑ j ∈ Finset.range (2*k), f j z) -
            2*t*(∑ j ∈ Finset.range k, f j z) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show 2*(k+1) = 2*k+1+1 by omega]
        simp only [Finset.sum_range_succ, ih]
        change _ + (f (2*k) z - f (2*k+1) z) = _
        rw [hpair]
        ring
    have hnat : Tendsto (fun k : ℕ => 2*k) atTop atTop := by
      apply tendsto_atTop_atTop.mpr
      intro b
      exact ⟨b, fun k hk => by omega⟩
    have hlim := hf.hasSum.tendsto_sum_nat
    rw [← hζ] at hlim
    have hlim' : Tendsto (fun k => ∑ j ∈ Finset.range k, d j z) atTop
        (𝓝 (riemannZeta z - 2*t*riemannZeta z)) := by
      simp only [hfinite]
      exact (hlim.comp hnat).sub (tendsto_const_nhds.mul hlim)
    exact (tendsto_nhds_unique ((hsum z (by linarith)).hasSum.tendsto_sum_nat) hlim').trans
      (by dsimp only [G, t]; ring)
  let U := {z : ℂ | 1/2 < z.re} ∩ {z : ℂ | 0 < z.im}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hcv : Convex ℝ U := by
    apply Convex.inter
    · apply convex_halfSpace_gt (f := Complex.re)
      constructor <;> intros <;> simp
    · apply convex_halfSpace_gt (f := Complex.im)
      constructor <;> intros <;> simp
  have hfd (n : ℕ) : Differentiable ℂ (f n) := by
    have hne : (↑(n+1) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [f, Complex.cpow_def_of_ne_zero hne]
    fun_prop
  have hF : DifferentiableOn ℂ F U := by
    intro z hz
    let R := ‖z‖ + 1
    let V := U ∩ Metric.ball 0 R
    have hV : IsOpen V := ho.inter Metric.isOpen_ball
    have hzV : z ∈ V := ⟨hz, by simp [Metric.mem_ball, R]⟩
    have hdV : DifferentiableOn ℂ F V := by
      apply Complex.differentiableOn_tsum_of_summable_norm (ha.mul_left R)
        (fun n => ((hfd (2*n)).sub (hfd (2*n+1))).differentiableOn) hV
      intro n w hw
      have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_ball] using (Metric.mem_ball.mp hw.2).le
      exact (bound w hw.1.1 n).trans
        (mul_le_mul_of_nonneg_right hwR (Real.rpow_nonneg (by positivity) _))
    exact ((hdV z hzV).differentiableAt (hV.mem_nhds hzV)).differentiableWithinAt
  have hG : DifferentiableOn ℂ G U := by
    intro z hz
    have hne : z ≠ 1 := by
      rintro rfl
      have hh : 0 < (1 : ℂ).im := hz.2
      norm_num at hh
    have hd := differentiableAt_riemannZeta hne
    apply DifferentiableAt.differentiableWithinAt
    simp only [G, Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  let c : ℂ := ⟨2, 1⟩
  have hc : c ∈ U := by constructor <;> norm_num [c]
  have hnb : {z : ℂ | 1 < z.re} ∈ 𝓝 c :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by norm_num [c])
  have hfg : F =ᶠ[𝓝 c] G := by
    filter_upwards [hnb] with z hz
    exact hdir z hz
  have heq : EqOn F G U := (hF.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hG.analyticOnNhd ho) hcv.isPreconnected hc hfg
  have htail : G s - (∑ n ∈ Finset.range N, d n s) = ∑' k, d (k+N) s := by
    rw [← heq (show s ∈ U from ⟨hs, hi⟩)]
    dsimp only [F]
    linear_combination -((hsum s hs).sum_add_tsum_nat_add N)
  have hmaj := ((summable_nat_add_iff N).mpr ha).mul_left ‖s‖
  have hn : Summable (fun k : ℕ => ‖d (k+N) s‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => bound s hs (k+N)) hmaj
  change ‖G s - ∑ n ∈ Finset.range N, d n s‖ ≤ ‖s‖ * ∑' k, a (k+N)
  rw [htail, ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hn).trans (hn.tsum_le_tsum (fun k => bound s hs (k+N)) hmaj)
```
