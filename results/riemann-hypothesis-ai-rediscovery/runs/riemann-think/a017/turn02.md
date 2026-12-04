```lean
open Filter
open scoped Topology

theorem zeta_eta_pair_enclosure {s : ℂ} (hs : 1 / 2 < s.re) (hi : 0 < s.im)
    (N : ℕ) :
    ‖(1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s -
      ∑ k ∈ Finset.range N,
        ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) -
         (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))‖ ≤
      ‖s‖ * ∑' k : ℕ, (((k + N : ℕ) : ℝ) + 1) ^ (-(3 / 2) : ℝ) := by
  let f (k : ℕ) (z : ℂ) := ((k : ℂ) + 1) ^ (-z)
  let d (k : ℕ) (z : ℂ) := f (2 * k) z - f (2 * k + 1) z
  let u (k : ℕ) := ((k : ℝ) + 1) ^ (-(3 / 2) : ℝ)
  have hu : Summable u := by
    have h : Summable (fun k : ℕ => (k : ℝ) ^ (-(3 / 2) : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa [u] using (summable_nat_add_iff 1).mpr h
  have hu0 (k : ℕ) : 0 ≤ u k := Real.rpow_nonneg (by positivity) _
  have hb (k : ℕ) (z : ℂ) (hz : 1 / 2 < z.re) : ‖d k z‖ ≤ ‖z‖ * u k := by
    have h := dyadic_cpow_step z (by linarith : -1 ≤ z.re)
      (X := (k : ℝ) + 1) (x := 2 * (k : ℝ) + 1) (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
    calc
      _ ≤ ‖z‖ * ((k : ℝ) + 1) ^ (-z.re - 1) := by simpa [d, f] using h
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by linarith : -z.re - 1 ≤ -(3 / 2))) (norm_nonneg _)
  have hds (z : ℂ) (hz : 1 / 2 < z.re) : Summable (fun k => d k z) :=
    (hu.mul_left ‖z‖).of_norm_bounded (fun k => hb k z hz)
  have hbase (k : ℕ) : (k : ℂ) + 1 ≠ 0 := by
    exact_mod_cast (show k + 1 ≠ 0 by omega)
  have hdf (k : ℕ) : Differentiable ℂ (f k) := by
    simp only [f, Complex.cpow_def_of_ne_zero (hbase k)]
    fun_prop
  let U := {z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | 0 < z.im}
  have ho : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt continuous_const Complex.continuous_im)
  have hcv : Convex ℝ U := by
    apply Convex.inter
    · apply convex_halfSpace_gt (f := Complex.re)
      constructor <;> intros <;> simp
    · apply convex_halfSpace_gt (f := Complex.im)
      constructor <;> intros <;> simp
  have hdiff : DifferentiableOn ℂ (fun z => ∑' k, d k z) U := by
    intro z hz
    let V := U ∩ Metric.ball (0 : ℂ) (‖z‖ + 1)
    have hV : IsOpen V := ho.inter Metric.isOpen_ball
    have hzV : z ∈ V := ⟨hz, by simp [Metric.mem_ball]⟩
    have hdV : DifferentiableOn ℂ (fun w => ∑' k, d k w) V := by
      apply Complex.differentiableOn_tsum_of_summable_norm (hu.mul_left (‖z‖ + 1))
        (fun k => ((hdf (2 * k)).sub (hdf (2 * k + 1))).differentiableOn) hV
      intro k w hw
      have hw' : ‖w‖ ≤ ‖z‖ + 1 := by
        simpa only [dist_zero_right] using (Metric.mem_ball.mp hw.2).le
      exact (hb k w hw.1.1).trans (mul_le_mul_of_nonneg_right hw' (hu0 k))
    exact ((hdV z hzV).differentiableAt (hV.mem_nhds hzV)).differentiableWithinAt
  have hfactor : Differentiable ℂ (fun z : ℂ => 1 - 2 * (2 : ℂ) ^ (-z)) := by
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  have hrhs : DifferentiableOn ℂ
      (fun z : ℂ => (1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z) U := by
    intro z hz
    have hz1 : z ≠ 1 := by
      rintro rfl
      simpa using hz.2
    exact ((hfactor z).mul (differentiableAt_riemannZeta hz1)).differentiableWithinAt
  have hright (z : ℂ) (hz : 1 < z.re) :
      ∑' k, d k z = (1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z := by
    let D (n : ℕ) := 1 / (n : ℂ) ^ z
    have hZ0 : ∑' n, D n = riemannZeta z := by
      dsimp only [D]
      symm
      first | exact zeta_eq_tsum_one_div_nat_cpow hz | exact?
    have hD : Summable D := by
      by_contra hn
      exact riemannZeta_ne_zero_of_one_le_re hz.le
        (hZ0.symm.trans (tsum_eq_zero_of_not_summable hn))
    have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
    have hzero : D 0 = 0 := by simp [D, Complex.zero_cpow hz0]
    have hZ1 : ∑' n, D (n + 1) = riemannZeta z := by
      simpa only [Finset.sum_range_one, hzero, zero_add, hZ0] using hD.sum_add_tsum_nat_add 1
    have hfD : (fun n => f n z) = (fun n => D (n + 1)) := by
      funext n
      simp [f, D, Complex.cpow_neg, one_div]
    have hZ : HasSum (fun n => f n z) (riemannZeta z) := by
      rw [hfD, ← hZ1]
      exact ((summable_nat_add_iff 1).mpr hD).hasSum
    have hp (x : ℝ) (hx : 0 < x) :
        (x : ℂ) ^ (-z) = Complex.exp ((Real.log x : ℂ) * (-z)) := by
      have hx' : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      rw [Complex.cpow_def_of_ne_zero hx', Complex.ofReal_log hx.le]
    have hscale (k : ℕ) : f (2 * k + 1) z = (2 : ℂ) ^ (-z) * f k z := by
      have he : ((2 * k + 1 : ℕ) : ℂ) + 1 = ((2 * ((k : ℝ) + 1) : ℝ) : ℂ) := by
        push_cast
        ring
      dsimp only [f]
      rw [he, hp _ (by positivity), Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
        (by positivity : (k : ℝ) + 1 ≠ 0), Complex.ofReal_add, add_mul, Complex.exp_add,
        ← hp 2 (by norm_num), ← hp ((k : ℝ) + 1) (by positivity)]
      simp
    have hfinite (n : ℕ) : ∑ k ∈ Finset.range n, d k z =
        ∑ k ∈ Finset.range (2 * n), f k z -
          2 * (2 : ℂ) ^ (-z) * ∑ k ∈ Finset.range n, f k z := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = (2 * n + 1) + 1 by omega]
        simp only [Finset.sum_range_succ, d, hscale]
        ring
    have ht : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun b => ⟨b, fun n hn => by omega⟩)
    have hlim : Tendsto (fun n => ∑ k ∈ Finset.range n, d k z) atTop
        (𝓝 (riemannZeta z - 2 * (2 : ℂ) ^ (-z) * riemannZeta z)) := by
      simp_rw [hfinite]
      exact (hZ.tendsto_sum_nat.comp ht).sub (tendsto_const_nhds.mul hZ.tendsto_sum_nat)
    exact (tendsto_nhds_unique (hds z (by linarith)).hasSum.tendsto_sum_nat hlim).trans (by ring)
  let p : ℂ := 2 + Complex.I
  have hpr : 1 < p.re := by norm_num [p, Complex.add_re]
  have hpU : p ∈ U := by
    exact ⟨show 1 / 2 < p.re by linarith only [hpr],
      show 0 < p.im by norm_num [p, Complex.add_im]⟩
  have hro : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  have hpm : p ∈ {z : ℂ | (1 : ℝ) < z.re} := hpr
  have hlocal : (fun z => ∑' k, d k z) =ᶠ[𝓝 p]
      (fun z => (1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z) := by
    filter_upwards [hro.mem_nhds hpm] with z hz using hright z hz
  have heq := (hdiff.analyticOnNhd ho).eqOn_of_preconnected_of_eventuallyEq
    (hrhs.analyticOnNhd ho) hcv.isPreconnected hpU hlocal
  have hAt : (∑' k : ℕ, d k s) = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s :=
    heq (show s ∈ U from ⟨hs, hi⟩)
  change ‖(1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s -
    ∑ k ∈ Finset.range N, d k s‖ ≤ ‖s‖ * ∑' k, u (k + N)
  have he := (hds s hs).sum_add_tsum_nat_add N
  rw [← hAt, ← he, add_sub_cancel_left]
  have hmaj := ((summable_nat_add_iff N).mpr hu).mul_left ‖s‖
  have hn := Summable.of_nonneg_of_le (fun k : ℕ => norm_nonneg (d (k + N) s))
    (fun k => hb (k + N) s hs) hmaj
  calc
    _ ≤ ∑' k : ℕ, ‖d (k + N) s‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' k : ℕ, ‖s‖ * u (k + N) := hn.tsum_le_tsum (fun k => hb (k + N) s hs) hmaj
    _ = _ := tsum_mul_left
```
