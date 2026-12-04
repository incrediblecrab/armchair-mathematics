```lean
open Set Filter
open scoped Topology

theorem zeta_paired_eta_hasSum {s : ℂ} (hs : 1 / 2 < s.re) (hi : 0 < s.im) :
    HasSum (fun n : ℕ =>
      ((2 * n + 1 : ℕ) : ℂ) ^ (-s) - ((2 * n + 2 : ℕ) : ℂ) ^ (-s))
      ((1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) := by
  let a (n : ℕ) (z : ℂ) := ((n + 1 : ℕ) : ℂ) ^ (-z)
  let A (n : ℕ) (z : ℂ) := a (2 * n) z - a (2 * n + 1) z
  change HasSum (fun n => A n s) _
  have psum (p : ℝ) (hp : p < -1) :
      Summable (fun n : ℕ => ((n : ℝ) + 1) ^ p) := by
    have H : Summable (fun n : ℕ => (n : ℝ) ^ p) := by
      first | exact Real.summable_nat_rpow.mpr hp | exact?
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr H
  have anorm (n : ℕ) (z : ℂ) : ‖a n z‖ = ((n : ℝ) + 1) ^ (-z.re) := by
    simpa [a] using Complex.norm_cpow_eq_rpow_re_of_pos
      (show 0 < (n : ℝ) + 1 by positivity) (-z)
  have right (z : ℂ) (hz : 1 < z.re) :
      HasSum (fun n => A n z) ((1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z) := by
    have ha : Summable (fun n => a n z) :=
      (psum (-z.re) (by linarith)).of_norm_bounded (fun n => (anorm n z).le)
    have hζ : riemannZeta z = ∑' n, a n z := by
      first
      | simpa [a, one_div, Complex.cpow_neg] using
          zeta_eq_tsum_one_div_nat_add_one_cpow hz
      | have he : riemannZeta z = ∑' n : ℕ, 1 / (n : ℂ) ^ z := by
          first | exact zeta_eq_tsum_one_div_nat_cpow hz | exact?
        have hnat : Summable (fun n : ℕ => (n : ℂ) ^ (-z)) :=
          (summable_nat_add_iff 1).mp ha
        have hnz : z ≠ 0 := by rintro rfl; norm_num at hz
        rw [he]
        simpa [a, one_div, Complex.cpow_neg, Complex.zero_cpow hnz,
          Complex.zero_cpow (neg_ne_zero.mpr hnz)] using
          (hnat.sum_add_tsum_nat_add 1).symm
    have hZ : HasSum (fun n => a n z) (riemannZeta z) := hζ ▸ ha.hasSum
    have hodd (n : ℕ) : a (2 * n + 1) z = (2 : ℂ) ^ (-z) * a n z := by
      have hp (x : ℝ) (hx : 0 < x) :
          (x : ℂ) ^ (-z) = Complex.exp ((Real.log x : ℂ) * (-z)) := by
        rw [Complex.ofReal_log hx.le,
          Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne' : (x : ℂ) ≠ 0)]
      have hn : 0 < (n : ℝ) + 1 := by positivity
      have htwo : (2 : ℂ) ^ (-z) = Complex.exp ((Real.log 2 : ℂ) * (-z)) := by
        simpa using hp 2 (by norm_num)
      dsimp only [a]
      rw [show ((2 * n + 1 + 1 : ℕ) : ℂ) = (↑((2 : ℝ) * ((n : ℝ) + 1)) : ℂ) by
            push_cast; ring,
          show ((n + 1 : ℕ) : ℂ) = (↑((n : ℝ) + 1) : ℂ) by simp,
          htwo, hp _ (mul_pos (by norm_num) hn), hp _ hn,
          Real.log_mul (by norm_num) hn.ne', Complex.ofReal_add, add_mul, Complex.exp_add]
    have ho : HasSum (fun n => a (2 * n + 1) z) ((2 : ℂ) ^ (-z) * riemannZeta z) := by
      simpa only [hodd] using hZ.mul_left ((2 : ℂ) ^ (-z))
    have he : Summable (fun n : ℕ => a (2 * n) z) :=
      ha.comp_injective (show Function.Injective (fun n : ℕ => 2 * n) by
        intro i j h
        change 2 * i = 2 * j at h
        omega)
    have heo : HasSum (fun n => a n z)
        ((∑' n : ℕ, a (2 * n) z) + (2 : ℂ) ^ (-z) * riemannZeta z) := by
      first
      | exact HasSum.even_add_odd (f := fun n => a n z) he.hasSum ho
      | exact he.hasSum.even_add_odd ho
    have hv := heo.unique hZ
    rw [show (1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z =
      (∑' n : ℕ, a (2 * n) z) - (2 : ℂ) ^ (-z) * riemannZeta z by
        linear_combination -hv]
    exact he.hasSum.sub ho
  let R := ‖s‖ + 4
  let U : Set ℂ := ({z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | 0 < z.im}) ∩ Metric.ball 0 R
  have hU : IsOpen U :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)).inter Metric.isOpen_ball
  have hconv : Convex ℝ U := by
    apply Convex.inter
    · apply Convex.inter
      · apply convex_halfSpace_gt (f := Complex.re)
        constructor <;> intros <;> simp
      · apply convex_halfSpace_gt (f := Complex.im)
        constructor <;> intros <;> simp
    · exact convex_ball _ _
  have hsu : s ∈ U := ⟨⟨hs, hi⟩, by simp [R, Metric.mem_ball]⟩
  have hM : Summable (fun n : ℕ => R * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ)) :=
    (psum _ (by norm_num)).mul_left R
  have hbound (n : ℕ) (z : ℂ) (hz : z ∈ U) :
      ‖A n z‖ ≤ R * ((n : ℝ) + 1) ^ (-(3 / 2) : ℝ) := by
    have hx : 1 / 2 < z.re := hz.1.1
    have hR : ‖z‖ ≤ R := by simpa using (Metric.mem_ball.mp hz.2).le
    have hstep := dyadic_cpow_step z (by linarith : -1 ≤ z.re)
      (X := (n : ℝ) + 1) (x := ((2 * n + 1 : ℕ) : ℝ)) (by positivity)
      (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
    calc
      ‖A n z‖ ≤ ‖z‖ * ((n : ℝ) + 1) ^ (-z.re - 1) := by
        simpa [A, a] using hstep
      _ ≤ _ := mul_le_mul hR
        (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
          (by linarith)) (Real.rpow_nonneg (by positivity) _) ((norm_nonneg z).trans hR)
  have da (n : ℕ) : Differentiable ℂ (a n) := by
    have hn : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    simp only [a, Complex.cpow_def_of_ne_zero hn]
    fun_prop
  have dA : DifferentiableOn ℂ (fun z => ∑' n, A n z) U :=
    Complex.differentiableOn_tsum_of_summable_norm hM
      (fun n => ((da (2 * n)).sub (da (2 * n + 1))).differentiableOn) hU hbound
  have dZ : DifferentiableOn ℂ
      (fun z : ℂ => (1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z) U := by
    intro z hz
    have hz1 : z ≠ 1 := by
      rintro rfl
      have h : 0 < (1 : ℂ).im := hz.1.2
      norm_num at h
    have hd := differentiableAt_riemannZeta hz1
    apply DifferentiableAt.differentiableWithinAt
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  let b : ℂ := s + 2
  have hbr : 1 < b.re := by simp [b, Complex.add_re] <;> linarith
  have hbu : b ∈ U := by
    refine ⟨⟨by change 1 / 2 < b.re; linarith, by simpa [b] using hi⟩, ?_⟩
    rw [Metric.mem_ball, dist_zero_right]
    calc
      ‖b‖ ≤ ‖s‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
      _ < R := by norm_num [R]
  have hlocal : (fun z => ∑' n, A n z) =ᶠ[𝓝 b]
      (fun z : ℂ => (1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z) := by
    have hV : IsOpen {z : ℂ | (1 : ℝ) < z.re} :=
      isOpen_lt continuous_const Complex.continuous_re
    have hbV : b ∈ {z : ℂ | (1 : ℝ) < z.re} := hbr
    filter_upwards [hV.mem_nhds hbV] with z hz
    exact (right z hz).tsum_eq
  have heq := (dA.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq
    (dZ.analyticOnNhd hU) hconv.isPreconnected hbu hlocal
  have hv : (∑' n, A n s) = (1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s := heq hsu
  rw [← hv]
  exact (hM.of_norm_bounded (fun n => hbound n s hsu)).hasSum

theorem zeta_paired_eta_truncation {s : ℂ} (hs : 1 / 2 < s.re) (hi : 0 < s.im)
    {N : ℕ} (hN : 0 < N) :
    ‖(1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s -
      ∑ n ∈ Finset.range N, (((2 * n + 1 : ℕ) : ℂ) ^ (-s) -
        ((2 * n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      ‖s‖ / (2 * s.re) * (2 * (N : ℝ) - 1) ^ (-s.re) := by
  let A (n : ℕ) : ℂ := ((2 * n + 1 : ℕ) : ℂ) ^ (-s) -
    ((2 * n + 1 + 1 : ℕ) : ℂ) ^ (-s)
  let K := ‖s‖ / (2 * s.re)
  let B (n : ℕ) : ℝ := K * (2 * (n : ℝ) - 1) ^ (-s.re)
  have hσ : 0 < s.re := by linarith
  have hK : 0 ≤ K := div_nonneg (norm_nonneg _) (by positivity)
  have hstep (n : ℕ) (hn : 0 < n) : ‖A n‖ ≤ B n - B (n + 1) := by
    let x := 2 * (n : ℝ) - 1
    let f (t : ℝ) := t ^ (-s.re)
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    have hx : 0 < x := by dsimp [x]; linarith
    have hd (t : ℝ) (ht : t ∈ Icc x (x + 2)) :
        HasDerivAt f ((-s.re) * t ^ (-s.re - 1)) t := by
      have ht0 : 0 < t := hx.trans_le ht.1
      exact Real.hasDerivAt_rpow_const (Or.inl ht0.ne')
    have hc : ContinuousOn f (Icc x (x + 2)) :=
      fun t ht => (hd t ht).continuousAt.continuousWithinAt
    have hf : DifferentiableOn ℝ f (Ioo x (x + 2)) :=
      fun t ht => (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    have hm : ∃ t ∈ Ioo x (x + 2),
        deriv f t = (f (x + 2) - f x) / (x + 2 - x) :=
      exists_deriv_eq_slope f (by linarith) hc hf
    obtain ⟨t, ht, he⟩ := hm
    rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv, show x + 2 - x = 2 by ring] at he
    have hp : (x + 2) ^ (-s.re - 1) ≤ t ^ (-s.re - 1) :=
      Real.rpow_le_rpow_of_nonpos (hx.trans ht.1) ht.2.le (by linarith)
    have htel : 2 * s.re * (x + 2) ^ (-s.re - 1) ≤ f x - f (x + 2) := by
      linarith only [he, mul_le_mul_of_nonneg_left hp hσ.le]
    have hh := dyadic_cpow_step s (by linarith : -1 ≤ s.re)
      (X := 2 * (n : ℝ) + 1) (x := ((2 * n + 1 : ℕ) : ℝ)) (by positivity) (by simp)
    have hx2 : x + 2 = 2 * (n : ℝ) + 1 := by dsimp [x]; ring
    have hnx : 2 * ((n + 1 : ℕ) : ℝ) - 1 = x + 2 := by
      push_cast
      dsimp [x]
      ring
    calc
      ‖A n‖ ≤ ‖s‖ * (x + 2) ^ (-s.re - 1) := by simpa [A, hx2] using hh
      _ = K * (2 * s.re * (x + 2) ^ (-s.re - 1)) := by
        dsimp only [K]
        field_simp [hσ.ne']
      _ ≤ K * (f x - f (x + 2)) := mul_le_mul_of_nonneg_left htel hK
      _ = B n - B (n + 1) := by
        change K * (x ^ (-s.re) - (x + 2) ^ (-s.re)) =
          K * x ^ (-s.re) - K * (2 * ((n + 1 : ℕ) : ℝ) - 1) ^ (-s.re)
        rw [hnx, mul_sub]
  have hb (m : ℕ) : ‖∑ k ∈ Finset.range m, A (k + N)‖ ≤ B N - B (m + N) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      calc
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add ih (hstep (m + N) (by omega)))
        _ = B N - B (m.succ + N) := by rw [Nat.succ_add]; ring
  have H : HasSum A ((1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s) :=
    zeta_paired_eta_hasSum hs hi
  have htail : Summable (fun k : ℕ => A (k + N)) := (summable_nat_add_iff N).mpr H.summable
  change ‖(1 - 2 * (2 : ℂ) ^ (-s)) * riemannZeta s - ∑ n ∈ Finset.range N, A n‖ ≤ B N
  rw [← H.tsum_eq, ← H.summable.sum_add_tsum_nat_add N, add_sub_cancel_left]
  apply le_of_tendsto_of_tendsto' htail.hasSum.tendsto_sum_nat.norm (tendsto_const_nhds (x := B N))
  intro m
  have hm : (1 : ℝ) ≤ ((m + N : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ m + N by omega)
  exact (hb m).trans (sub_le_self _ (mul_nonneg hK (Real.rpow_nonneg (by linarith) _)))
```
