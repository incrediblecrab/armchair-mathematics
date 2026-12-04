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
    exact (summable_nat_add_iff 1).mpr h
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
      simpa [f, Complex.cpow_neg, one_div] using zeta_eq_tsum_one_div_nat_add_one_cpow hz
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

private theorem eta_certificate_tail (N : ℕ) (hN : 0 < N) :
    (∑' k : ℕ, ((↑(k + N + 1) : ℝ) ^ (-(3 / 2) : ℝ))) ≤
      2 / Real.sqrt (N : ℝ) := by
  let v (n : ℕ) := 2 / Real.sqrt (n : ℝ)
  have step (n : ℕ) (hn : 0 < n) :
      ((↑(n + 1) : ℝ) ^ (-(3 / 2) : ℝ)) ≤ v n - v (n + 1) := by
    let x := Real.sqrt (n : ℝ)
    let y := Real.sqrt ((n + 1 : ℕ) : ℝ)
    have hx : 0 < x := Real.sqrt_pos.mpr (by exact_mod_cast hn)
    have hy : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hxy : x ≤ y := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ n)
    have hx2 : x ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hy2 : y ^ 2 = (n : ℝ) + 1 := by
      simpa [y] using Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (n + 1))
    have hid : (y - x) * (y + x) = 1 := by nlinarith only [hx2, hy2]
    have hden : x * (y + x) ≤ 2 * y ^ 2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ x + 2*y by positivity)]
    have hpow : y ^ 3 = ((↑(n + 1) : ℝ) ^ (3 / 2 : ℝ)) := by
      dsimp only [y]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
      <;> norm_num
    change _ ≤ 2 / x - 2 / y
    calc
      _ = 1 / y ^ 3 := by rw [one_div, hpow, Real.rpow_neg (by positivity)]
      _ ≤ 2 / (x * y * (y + x)) := by
        apply (div_le_div_iff₀ (pow_pos hy _) (mul_pos (mul_pos hx hy) (add_pos hy hx))).mpr
        nlinarith only [mul_le_mul_of_nonneg_right hden hy.le]
      _ = (2 * ((y - x) * (y + x))) / (x * y * (y + x)) := by rw [hid, mul_one]
      _ = _ := by field_simp [hx.ne', hy.ne', (add_pos hy hx).ne'] <;> ring
  have hfin (k : ℕ) :
      (∑ j ∈ Finset.range k, ((↑(j + N + 1) : ℝ) ^ (-(3 / 2) : ℝ))) ≤
        v N - v (k + N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      exact (add_le_add ih (step (k + N) (by omega))).trans_eq
        (by simp only [Nat.succ_add, Nat.succ_eq_add_one]; ring)
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2) : ℝ)) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have ht := (summable_nat_add_iff N).mpr ((summable_nat_add_iff 1).mpr hs)
  exact le_of_tendsto_of_tendsto' ht.hasSum.tendsto_sum_nat tendsto_const_nhds
    (fun k => (hfin k).trans (sub_le_self _ (by dsimp [v]; positivity)))

set_option maxHeartbeats 4000000 in
private theorem eta_certificate_exp_error {u : ℂ} {t : ℝ} (hu : ‖u‖ ≤ t) :
    ‖Complex.exp u - 1 - u‖ ≤ Real.exp t * t^2 := by
  let D := Metric.closedBall (0 : ℂ) t
  have ht := (norm_nonneg u).trans hu
  have h0 : (0 : ℂ) ∈ D := Metric.mem_closedBall_self ht
  have huD : u ∈ D := Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using hu)
  have norm_le (z : ℂ) (hz : z ∈ D) : ‖z‖ ≤ t := by
    simpa only [dist_zero_right] using Metric.mem_closedBall.mp hz
  have cv : Convex ℝ D := convex_closedBall _ _
  have hd (z : ℂ) (_ : z ∈ D) :
      HasDerivWithinAt Complex.exp (Complex.exp z) D z :=
    (Complex.hasDerivAt_exp z).hasDerivWithinAt
  have hb (z : ℂ) (hz : z ∈ D) : ‖Complex.exp z‖ ≤ Real.exp t := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.mpr ((Complex.re_le_norm z).trans (norm_le z hz))
  have h1 (z : ℂ) (hz : z ∈ D) : ‖Complex.exp z - 1‖ ≤ Real.exp t * t := by
    have h : ‖Complex.exp z - Complex.exp 0‖ ≤ Real.exp t * ‖z - 0‖ :=
      cv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 hz
    simp only [Complex.exp_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_le z hz) (Real.exp_pos _).le)
  let g : ℂ → ℂ := fun w => Complex.exp w - w
  have hg (z : ℂ) (_ : z ∈ D) :
      HasDerivWithinAt g (Complex.exp z - 1) D z :=
    ((Complex.hasDerivAt_exp z).sub (hasDerivAt_id z)).hasDerivWithinAt
  have h : ‖g u - g 0‖ ≤ (Real.exp t * t) * ‖u - 0‖ :=
    cv.norm_image_sub_le_of_norm_hasDerivWithin_le hg h1 h0 huD
  simp only [g, Complex.exp_zero, sub_zero] at h
  rw [show Complex.exp u - 1 - u = Complex.exp u - u - 1 by ring]
  exact (h.trans (mul_le_mul_of_nonneg_left hu (mul_nonneg (Real.exp_pos _).le ht))).trans_eq
    (by ring)

set_option maxHeartbeats 1500000 in
theorem notP_of_finite_eta_affine_certificate (N : ℕ) (hN : 0 < N)
    (c : ℂ) (r b : ℝ) (hr : 0 < r)
    (hl : 1 / 2 < c.re - r) (hu : c.re + r < 1) (hi : r < c.im) :
    let p (m : ℕ) := (m : ℂ) ^ (-c)
    let q (m : ℕ) := -Complex.log (m : ℂ)
    let A := ∑ n ∈ Finset.range N, (p (2*n+1) - p (2*n+2))
    let B := ∑ n ∈ Finset.range N,
      (p (2*n+1) * q (2*n+1) - p (2*n+2) * q (2*n+2))
    let e (m : ℕ) := ‖p m‖ * (Real.exp (‖q m‖ * r) * (‖q m‖ * r)^2)
    let E := ∑ n ∈ Finset.range N, (e (2*n+1) + e (2*n+2))
    ‖A‖ + 2 * ‖c‖ / Real.sqrt (N : ℝ) < b * ‖1 - 2 * (2 : ℂ)^(-c)‖ →
    3*b + ‖A‖ + E + 2 * (‖c‖ + r) / Real.sqrt (N : ℝ) ≤ ‖B‖ * r →
    ¬ P := by
  let p (m : ℕ) (z : ℂ) := (m : ℂ)^(-z)
  let q (m : ℕ) := -Complex.log (m : ℂ)
  let S (z : ℂ) := ∑ n ∈ Finset.range N, (p (2*n+1) z - p (2*n+2) z)
  let B := ∑ n ∈ Finset.range N,
    (p (2*n+1) c * q (2*n+1) - p (2*n+2) c * q (2*n+2))
  let e (m : ℕ) := ‖p m c‖ * (Real.exp (‖q m‖ * r) * (‖q m‖ * r)^2)
  let E := ∑ n ∈ Finset.range N, (e (2*n+1) + e (2*n+2))
  let H (z : ℂ) := 1 - 2 * (2 : ℂ)^(-z)
  change ‖S c‖ + 2 * ‖c‖ / Real.sqrt (N : ℝ) < b * ‖H c‖ →
    3*b + ‖S c‖ + E + 2 * (‖c‖ + r) / Real.sqrt (N : ℝ) ≤ ‖B‖ * r → ¬ P
  intro hcen hbd
  let l (m : ℕ) (z : ℂ) := p m z - (p m c + p m c * q m * (z-c))
  have herr (m : ℕ) (hm : 0 < m) (z : ℂ) (hz : ‖z-c‖ ≤ r) : ‖l m z‖ ≤ e m := by
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hp (w : ℂ) : p m w = Complex.exp (q m * w) := by
      simp only [p, q, Complex.cpow_def_of_ne_zero hm', neg_mul, mul_neg]
    have hshift : p m z = p m c * Complex.exp (q m * (z-c)) := by
      rw [hp z, hp c, ← Complex.exp_add]
      congr 1 <;> ring
    have hid : l m z = p m c * (Complex.exp (q m * (z-c)) - 1 - q m * (z-c)) := by
      dsimp only [l]
      rw [hshift]
      ring
    rw [hid, norm_mul]
    exact mul_le_mul_of_nonneg_left (eta_certificate_exp_error
      (u := q m * (z-c)) (t := ‖q m‖ * r)
      (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (norm_nonneg _)
  have hlin (z : ℂ) (hz : ‖z-c‖ ≤ r) : ‖S z - (S c + B*(z-c))‖ ≤ E := by
    have hid : S z - (S c + B*(z-c)) =
        ∑ n ∈ Finset.range N, (l (2*n+1) z - l (2*n+2) z) := by
      dsimp only [S, B]
      rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun n _ => by dsimp only [l]; ring)
    rw [hid]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
    intro n _
    exact (norm_sub_le _ _).trans
      (add_le_add (herr (2*n+1) (by omega) z hz) (herr (2*n+2) (by omega) z hz))
  have tail (z : ℂ) (hz : 1/2 < z.re) (hzi : 0 < z.im) :
      ‖H z * riemannZeta z - S z‖ ≤ 2 * ‖z‖ / Real.sqrt (N : ℝ) :=
    (eta_pair_truncation_right hz hzi N).trans
      ((mul_le_mul_of_nonneg_left (eta_certificate_tail N hN) (norm_nonneg z)).trans_eq (by ring))
  have coords (z : ℂ) (hz : ‖z-c‖ ≤ r) : 1/2 < z.re ∧ z.re < 1 ∧ 0 < z.im := by
    obtain ⟨hx, hx'⟩ := abs_le.mp ((Complex.abs_re_le_norm (z-c)).trans hz)
    obtain ⟨hy, hy'⟩ := abs_le.mp ((Complex.abs_im_le_norm (z-c)).trans hz)
    simp only [Complex.sub_re, Complex.sub_im] at hx hx' hy hy'
    exact ⟨by linarith, by linarith, by linarith⟩
  have hcl (z : ℂ) (hz : z ∈ closure (Metric.ball c r)) : ‖z-c‖ ≤ r := by
    have hz' : z ∈ Metric.closedBall c r :=
      (closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall) hz
    simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hz'
  have hbounded : Bornology.IsBounded (Metric.ball c r) := by
    first | exact Metric.isBounded_ball | exact Metric.isBounded_ball .. | exact?
  apply notP_of_boundary_gap (U := Metric.ball c r) (z₀ := c) (b := b) hbounded
    (fun z hz => ⟨(coords z (hcl z hz)).1, (coords z (hcl z hz)).2.1⟩)
    (Metric.mem_ball_self hr)
  · have ht := tail c (by linarith) (by linarith)
    have h := norm_add_le (H c * riemannZeta c - S c) (S c)
    rw [sub_add_cancel, norm_mul] at h
    by_contra! hh
    linarith only [h, ht, hcen, mul_le_mul_of_nonneg_left hh (norm_nonneg (H c))]
  · intro w hw
    have hw' : ‖w-c‖ = r := by
      apply le_antisymm (hcl w hw.1)
      apply le_of_not_gt
      intro hlt
      have hin : w ∈ Metric.ball c r := Metric.mem_ball.mpr (by simpa only [dist_eq_norm] using hlt)
      exact hw.2 (by rwa [Metric.isOpen_ball.interior_eq])
    obtain ⟨hwlo, _, hwim⟩ := coords w hw'.le
    have ht := tail w hwlo hwim
    have hs := hlin w hw'.le
    have hwmag : ‖w‖ ≤ ‖c‖ + r := by
      calc
        ‖w‖ = ‖c + (w-c)‖ := by congr 1 <;> ring
        _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [hw'])
    have ht' := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hwmag
      (by norm_num : (0 : ℝ) ≤ 2)) (Real.sqrt_nonneg (N : ℝ))
    have hfac : ‖H w‖ ≤ 3 := by
      have hpow : ‖(2 : ℂ)^(-w)‖ = (2 : ℝ)^(-w.re) := by
        simpa using Complex.norm_cpow_eq_rpow_re_of_pos (show (0 : ℝ) < 2 by norm_num) (-w)
      have hle : (2 : ℝ)^(-w.re) ≤ 1 := by
        simpa only [Real.rpow_zero] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (show -w.re ≤ 0 by linarith)
      have h := norm_sub_le (1 : ℂ) (2 * (2 : ℂ)^(-w))
      rw [norm_one, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, hpow] at h
      change ‖1 - 2 * (2 : ℂ)^(-w)‖ ≤ 3
      linarith only [h, hle]
    have h₁ := norm_sub_le (H w * riemannZeta w) (H w * riemannZeta w - S w)
    rw [show H w * riemannZeta w - (H w * riemannZeta w - S w) = S w by ring,
      norm_mul] at h₁
    have h₂ := norm_sub_le (S w) (S w - (S c + B*(w-c)))
    rw [show S w - (S w - (S c + B*(w-c))) = S c + B*(w-c) by ring] at h₂
    have h₃ := norm_sub_le (S c + B*(w-c)) (S c)
    rw [show S c + B*(w-c) - S c = B*(w-c) by ring, norm_mul, hw'] at h₃
    linarith only [h₁, h₂, h₃, ht, ht', hs, hbd,
      mul_le_mul_of_nonneg_right hfac (norm_nonneg (riemannZeta w))]
```
