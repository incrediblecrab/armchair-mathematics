```lean
open Set Filter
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
      exact (zeta_eq_tsum_one_div_nat_cpow hz).symm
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
  have hpU : p ∈ U :=
    ⟨show 1 / 2 < p.re by linarith only [hpr],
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

theorem zeta_eta_pair_finite_error {s : ℂ} (hs : 1 / 2 < s.re) (hi : 0 < s.im)
    {N : ℕ} (hN : 0 < N) :
    ‖(1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s -
      ∑ k ∈ Finset.range N,
        ((((2 * k : ℕ) : ℂ) + 1) ^ (-s) -
         (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-s))‖ ≤
      2 * ‖s‖ / Real.sqrt (N : ℝ) := by
  let u (n : ℕ) : ℝ := ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ)
  let B (n : ℕ) : ℝ := 2 / Real.sqrt (n : ℝ)
  have hexp (t : ℝ) (ht : 0 ≤ t) :
      t ^ (-(3 / 2) : ℝ) = ((Real.sqrt t) ^ 3)⁻¹ := by
    rw [Real.rpow_neg ht, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast (t ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul ht] <;> norm_num
  have hstep (n : ℕ) (hn : 0 < n) : u n ≤ B n - B (n + 1) := by
    let x := Real.sqrt (n : ℝ)
    let y := Real.sqrt ((n : ℝ) + 1)
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    have hx : 0 < x := Real.sqrt_pos.2 hn'
    have hy : 0 < y := Real.sqrt_pos.2 (by positivity)
    have hxy : x ≤ y := Real.sqrt_le_sqrt (show (n : ℝ) ≤ (n : ℝ) + 1 by linarith)
    have hx2 : x ^ 2 = (n : ℝ) := Real.sq_sqrt hn'.le
    have hy2 : y ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hid : (y - x) * (y + x) = 1 := by nlinarith only [hx2, hy2]
    have hquad : x * (y + x) ≤ 2 * y ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2 * y + x by linarith)]
    have hlin : x ≤ 2 * y ^ 2 * (y - x) := calc
      x = x * ((y - x) * (y + x)) := by rw [hid, mul_one]
      _ = (x * (y + x)) * (y - x) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hquad (sub_nonneg.mpr hxy)
    simp only [u, B, Nat.cast_add, Nat.cast_one]
    rw [hexp _ (by positivity)]
    change (y ^ 3)⁻¹ ≤ 2 / x - 2 / y
    calc
      (y ^ 3)⁻¹ = 1 / y ^ 3 := (one_div _).symm
      _ ≤ (2 * (y - x)) / (x * y) := by
        apply (div_le_div_iff₀ (pow_pos hy _) (mul_pos hx hy)).2
        nlinarith only [mul_le_mul_of_nonneg_right hlin hy.le]
      _ = 2 / x - 2 / y := by field_simp [hx.ne', hy.ne'] <;> ring
  have hpartial (K : ℕ) :
      (∑ k ∈ Finset.range K, u (k + N)) ≤ B N - B (K + N) := by
    induction K with
    | zero => simp
    | succ K ih =>
      rw [Finset.sum_range_succ, show K.succ + N = (K + N) + 1 by omega]
      linarith only [ih, hstep (K + N) (by omega)]
  have hu : Summable u := by
    have h : Summable (fun k : ℕ => (k : ℝ) ^ (-(3 / 2) : ℝ)) :=
      Real.summable_nat_rpow.mpr (by norm_num)
    simpa [u] using (summable_nat_add_iff 1).mpr h
  have hshift : Summable (fun k : ℕ => u (k + N)) := (summable_nat_add_iff N).mpr hu
  have htail : (∑' k : ℕ, u (k + N)) ≤ B N := by
    apply le_of_tendsto_of_tendsto' hshift.hasSum.tendsto_sum_nat
      (tendsto_const_nhds (x := B N))
    intro K
    exact (hpartial K).trans (sub_le_self _ (div_nonneg (by norm_num) (Real.sqrt_nonneg _)))
  calc
    _ ≤ ‖s‖ * ∑' k : ℕ, u (k + N) := zeta_eta_pair_enclosure hs hi N
    _ ≤ ‖s‖ * B N := mul_le_mul_of_nonneg_left htail (norm_nonneg _)
    _ = _ := by dsimp only [B]; ring

noncomputable def etaPairCutoff (N : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range N,
    ((((2 * k : ℕ) : ℂ) + 1) ^ (-z) - (((2 * k + 1 : ℕ) : ℂ) + 1) ^ (-z))

noncomputable def etaPairCutoffLip (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N,
    (‖Complex.log (((2 * k : ℕ) : ℂ) + 1)‖ +
     ‖Complex.log (((2 * k + 1 : ℕ) : ℂ) + 1)‖)

theorem notP_of_eta_pair_mesh {U : Set ℂ} (hU : Bornology.IsBounded U)
    (hstrip : ∀ w ∈ closure U, 1 / 2 < w.re ∧ w.re < 1 ∧ 0 < w.im)
    {R δ b : ℝ} (hR : ∀ w ∈ closure U, ‖w‖ ≤ R)
    {c : ℂ} (hcU : c ∈ U) {N : ℕ} (hN : 0 < N) (T : Finset ℂ)
    (hnet : ∀ w ∈ frontier U, ∃ t ∈ T, 1 / 2 < t.re ∧ dist t w ≤ δ)
    (hc : ‖etaPairCutoff N c‖ + 2 * ‖c‖ / Real.sqrt (N : ℝ) <
      ‖1 - 2 * (2 : ℂ) ^ (-c)‖ * b)
    (hsamples : ∀ t ∈ T, 3 * b + 2 * R / Real.sqrt (N : ℝ) +
      etaPairCutoffLip N * δ < ‖etaPairCutoff N t‖) : ¬ P := by
  let H := {z : ℂ | 1 / 2 < z.re}
  let f (k : ℕ) (z : ℂ) := ((k : ℂ) + 1) ^ (-z)
  have hcv : Convex ℝ H := by
    apply convex_halfSpace_gt (f := Complex.re)
    constructor <;> intros <;> simp
  have hn (k : ℕ) {z : ℂ} (hz : z ∈ H) : ‖f k z‖ ≤ 1 := by
    have hr : 1 / 2 < z.re := hz
    have he : ‖f k z‖ = ((k : ℝ) + 1) ^ (-z.re) := by
      simpa [f] using Complex.norm_cpow_eq_rpow_re_of_pos
        (show 0 < (k : ℝ) + 1 by positivity) (-z)
    rw [he]
    calc
      _ ≤ ((k : ℝ) + 1) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le
        (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith only [hr])
      _ = 1 := Real.rpow_zero _
  have hlip (k : ℕ) {x y : ℂ} (hx : x ∈ H) (hy : y ∈ H) :
      ‖f k x - f k y‖ ≤ ‖Complex.log ((k : ℂ) + 1)‖ * ‖x - y‖ := by
    have ha : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (show k + 1 ≠ 0 by omega)
    let l := Complex.log ((k : ℂ) + 1)
    have hd (v : ℂ) : HasDerivAt (f k) (f k v * (-l)) v := by
      simpa [f, l, Function.comp_def, Complex.cpow_def_of_ne_zero ha] using
        ((Complex.hasDerivAt_exp (l * (-v))).comp v (((hasDerivAt_id v).neg).const_mul l))
    have hb (v : ℂ) (hv : v ∈ H) : ‖f k v * (-l)‖ ≤ ‖l‖ := by
      rw [norm_mul, norm_neg]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hn k hv) (norm_nonneg l)
    exact hcv.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun v _ => (hd v).hasDerivWithinAt) hb hy hx
  have hcut {x y : ℂ} (hx : x ∈ H) (hy : y ∈ H) :
      ‖etaPairCutoff N x - etaPairCutoff N y‖ ≤ etaPairCutoffLip N * ‖x - y‖ := by
    let d (k : ℕ) (z : ℂ) := f (2 * k) z - f (2 * k + 1) z
    change ‖(∑ k ∈ Finset.range N, d k x) - ∑ k ∈ Finset.range N, d k y‖ ≤ _
    rw [← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    unfold etaPairCutoffLip
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro k _
    have he : d k x - d k y = (f (2 * k) x - f (2 * k) y) -
        (f (2 * k + 1) x - f (2 * k + 1) y) := by dsimp only [d]; ring
    rw [he, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hlip _ hx hy) (hlip _ hx hy))
  let B (z : ℂ) := 1 - 2 * (2 : ℂ) ^ (-z)
  have happrox (w : ℂ) (hw : w ∈ closure U) :
      ‖B w * riemannZeta w - etaPairCutoff N w‖ ≤ 2 * ‖w‖ / Real.sqrt (N : ℝ) :=
    zeta_eta_pair_finite_error (hstrip w hw).1 (hstrip w hw).2.2 hN
  refine notP_of_boundary_gap hU (fun w hw => ⟨(hstrip w hw).1, (hstrip w hw).2.1⟩)
    hcU (b := b) ?_ ?_
  · have htri := norm_add_le (B c * riemannZeta c - etaPairCutoff N c) (etaPairCutoff N c)
    rw [sub_add_cancel, norm_mul] at htri
    change ‖etaPairCutoff N c‖ + 2 * ‖c‖ / Real.sqrt (N : ℝ) < ‖B c‖ * b at hc
    by_contra! hge
    have hm := mul_le_mul_of_nonneg_left hge (norm_nonneg (B c))
    linarith only [hm, hc, htri, happrox c (subset_closure hcU)]
  · intro w hw
    have hwcl : w ∈ closure U := hw.1
    have hwH : w ∈ H := (hstrip w hwcl).1
    obtain ⟨t, ht, htH, hd⟩ := hnet w hw
    rw [dist_eq_norm] at hd
    have hL : 0 ≤ etaPairCutoffLip N := by
      unfold etaPairCutoffLip
      exact Finset.sum_nonneg (fun _ _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    have hm := (hcut (show t ∈ H from htH) hwH).trans (mul_le_mul_of_nonneg_left hd hL)
    have httri := norm_add_le (etaPairCutoff N t - etaPairCutoff N w) (etaPairCutoff N w)
    rw [sub_add_cancel] at httri
    have hwtri := norm_sub_le (B w * riemannZeta w) (B w * riemannZeta w - etaPairCutoff N w)
    rw [show B w * riemannZeta w - (B w * riemannZeta w - etaPairCutoff N w) =
      etaPairCutoff N w by abel, norm_mul] at hwtri
    have hp : ‖(2 : ℂ) ^ (-w)‖ ≤ 1 := by
      simpa only [f, show ((1 : ℕ) : ℂ) + 1 = 2 by norm_num] using hn 1 hwH
    have hB : ‖B w‖ ≤ 3 := calc
      _ ≤ ‖(1 : ℂ)‖ + ‖2 * (2 : ℂ) ^ (-w)‖ := norm_sub_le _ _
      _ = 1 + 2 * ‖(2 : ℂ) ^ (-w)‖ := by norm_num [norm_mul]
      _ ≤ 3 := by linarith only [hp]
    have hprod := mul_le_mul_of_nonneg_right hB (norm_nonneg (riemannZeta w))
    have htail : 2 * ‖w‖ / Real.sqrt (N : ℝ) ≤ 2 * R / Real.sqrt (N : ℝ) := by
      simp only [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hR w hwcl) (by norm_num))
        (inv_nonneg.mpr (Real.sqrt_nonneg _))
    linarith only [hsamples t ht, hm, httri, hwtri, happrox w hwcl, hprod, htail]
```
