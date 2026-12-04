```lean
open Set Filter
open scoped Topology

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
    have h := cv.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb h0 hz
    simp only [Complex.exp_zero, sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (norm_le z hz) (Real.exp_pos _).le)
  have hg (z : ℂ) (_ : z ∈ D) :
      HasDerivWithinAt (fun w : ℂ => Complex.exp w - w) (Complex.exp z - 1) D z :=
    ((Complex.hasDerivAt_exp z).sub (hasDerivAt_id z)).hasDerivWithinAt
  calc
    ‖Complex.exp u - 1 - u‖ = ‖(Complex.exp u - u) - (Complex.exp 0 - 0)‖ := by
      rw [Complex.exp_zero, sub_zero]
      congr 1 <;> ring
    _ ≤ (Real.exp t * t) * ‖u - 0‖ :=
      cv.norm_image_sub_le_of_norm_hasDerivWithin_le hg h1 h0 huD
    _ ≤ (Real.exp t * t) * t := mul_le_mul_of_nonneg_left
      (by simpa only [sub_zero] using hu) (mul_nonneg (Real.exp_pos _).le ht)
    _ = _ := by ring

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
