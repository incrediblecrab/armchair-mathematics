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
    have H : Summable (fun n : ℕ => (n : ℝ) ^ p) := Real.summable_nat_rpow.mpr hp
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr H
  have anorm (n : ℕ) (z : ℂ) : ‖a n z‖ = ((n : ℝ) + 1) ^ (-z.re) := by
    simpa [a] using Complex.norm_cpow_eq_rpow_re_of_pos
      (show 0 < (n : ℝ) + 1 by positivity) (-z)
  have right (z : ℂ) (hz : 1 < z.re) :
      HasSum (fun n => A n z) ((1 - 2 * (2 : ℂ) ^ (-z)) * riemannZeta z) := by
    have ha : Summable (fun n => a n z) :=
      (psum (-z.re) (by linarith)).of_norm_bounded (fun n => (anorm n z).le)
    have hζ : riemannZeta z = ∑' n, a n z := by
      simpa [a, one_div, Complex.cpow_neg] using zeta_eq_tsum_one_div_nat_add_one_cpow hz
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
        ((∑' n : ℕ, a (2 * n) z) + (2 : ℂ) ^ (-z) * riemannZeta z) :=
      HasSum.even_add_odd (f := fun n => a n z) he.hasSum ho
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

open Metric

noncomputable def etaPairSum (N : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.range N, (((2 * n + 1 : ℕ) : ℂ) ^ (-z) -
    ((2 * n + 2 : ℕ) : ℂ) ^ (-z))

noncomputable def etaPairError (N : ℕ) (z : ℂ) : ℝ :=
  ‖z‖ / (2 * z.re) * (2 * (N : ℝ) - 1) ^ (-z.re)

theorem notP_of_two_eta_samples {c p : ℂ} {r R b : ℝ} {N : ℕ}
    (hN : 0 < N) (hr : 0 < r) (hR : 0 < R) (hp : dist p c = r)
    (hl : 1 / 2 < c.re - (r + R)) (hu : c.re + (r + R) < 1)
    (hi : r + R < c.im)
    (hcenter : ‖etaPairSum N c‖ + etaPairError N c <
      ‖1 - 2 * (2 : ℂ) ^ (-c)‖ * b)
    (hgap : 3 * b + 2 * (‖etaPairSum N c‖ + etaPairError N c) +
      2 * (2 * (2 + ‖c‖ + r + R) / R ^ 2) * r ^ 2 ≤
      ‖etaPairSum N p‖ - etaPairError N p) : ¬ P := by
  let g (z : ℂ) := 1 - 2 * (2 : ℂ) ^ (-z)
  let F (z : ℂ) := g z * riemannZeta z
  let M := 2 + ‖c‖ + r + R
  let K := 2 * M / R ^ 2
  let A := ‖etaPairSum N c‖ + etaPairError N c
  let D := ‖etaPairSum N p‖ - etaPairError N p
  change A < ‖g c‖ * b at hcenter
  change 3 * b + 2 * A + 2 * K * r ^ 2 ≤ D at hgap
  have outer (z : ℂ) (hz : z ∈ closedBall c (r + R)) :
      1 / 2 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ ‖z‖ ≤ ‖c‖ + r + R := by
    have hh := mem_closedBall.mp hz
    rw [dist_eq_norm] at hh
    obtain ⟨hx, hx'⟩ := abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hh)
    have hy := (abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans hh)).1
    rw [Complex.sub_re] at hx hx'
    rw [Complex.sub_im] at hy
    have ht := norm_add_le (z - c) c
    rw [sub_add_cancel] at ht
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have incl (z : ℂ) (hz : z ∈ closedBall c r) : z ∈ closedBall c (r + R) :=
    mem_closedBall.mpr ((mem_closedBall.mp hz).trans (by linarith))
  have hcB : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hpB : p ∈ closedBall c r := mem_closedBall.mpr hp.le
  have approxF (z : ℂ) (hz : z ∈ closedBall c (r + R)) (n : ℕ) (hn : 0 < n) :
      ‖F z - etaPairSum n z‖ ≤ etaPairError n z :=
    zeta_paired_eta_truncation (outer z hz).1 (outer z hz).2.2.1 hn
  have upperF (z : ℂ) (hz : z ∈ closedBall c (r + R)) (n : ℕ) (hn : 0 < n) :
      ‖F z‖ ≤ ‖etaPairSum n z‖ + etaPairError n z := by
    have ht := norm_add_le (F z - etaPairSum n z) (etaPairSum n z)
    rw [sub_add_cancel] at ht
    linarith only [ht, approxF z hz n hn]
  have hFc : ‖F c‖ ≤ A := upperF c (incl c hcB) N hN
  have hFp : D ≤ ‖F p‖ := by
    have ht := norm_sub_le (F p) (F p - etaPairSum N p)
    rw [show F p - (F p - etaPairSum N p) = etaPairSum N p by abel] at ht
    dsimp only [D]
    linarith only [ht, approxF p (incl p hpB) N hN]
  have hpow (z : ℂ) (hz : z ∈ closedBall c (r + R)) :
      ‖(2 : ℂ) ^ (-z)‖ ≤ 1 := by
    have he : ‖(2 : ℂ) ^ (-z)‖ = (2 : ℝ) ^ (-z.re) := by
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos
        (show (0 : ℝ) < 2 by norm_num) (-z)
    rw [he]
    simpa only [Real.rpow_zero] using
      (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
        (show -z.re ≤ 0 by linarith [(outer z hz).1]))
  have hg (z : ℂ) (hz : z ∈ closedBall c (r + R)) : ‖g z‖ ≤ 3 := by
    have ht := norm_sub_le (1 : ℂ) (2 * (2 : ℂ) ^ (-z))
    rw [norm_mul, norm_one] at ht
    change ‖1 - 2 * (2 : ℂ) ^ (-z)‖ ≤ 3
    norm_num at ht
    linarith only [ht, hpow z hz]
  have hM (z : ℂ) (hz : z ∈ closedBall c (r + R)) : ‖F z‖ ≤ M := by
    have hS : ‖etaPairSum 1 z‖ ≤ 2 := by
      have ht := norm_sub_le (1 : ℂ) ((2 : ℂ) ^ (-z))
      rw [norm_one] at ht
      calc
        ‖etaPairSum 1 z‖ = ‖1 - (2 : ℂ) ^ (-z)‖ := by simp [etaPairSum]
        _ ≤ 2 := by linarith only [ht, hpow z hz]
    have hE : etaPairError 1 z ≤ ‖z‖ := by
      have hx : 1 ≤ 2 * z.re := by linarith [(outer z hz).1]
      have hpos : 0 < 2 * z.re := by linarith
      calc
        etaPairError 1 z = ‖z‖ / (2 * z.re) := by norm_num [etaPairError]
        _ ≤ ‖z‖ := (div_le_iff₀ hpos).mpr (le_mul_of_one_le_right (norm_nonneg _) hx)
    dsimp only [M]
    linarith only [upperF z hz 1 (by decide), hS, hE, (outer z hz).2.2.2]
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hdF : DifferentiableOn ℂ F ({1}ᶜ : Set ℂ) := by
    intro z hz
    have hn : z ≠ 1 := hz
    have hd := differentiableAt_riemannZeta hn
    apply DifferentiableAt.differentiableWithinAt
    dsimp only [F, g]
    simp only [Complex.cpow_def_of_ne_zero (by norm_num : (2 : ℂ) ≠ 0)]
    fun_prop
  have hAF (z : ℂ) (hz : z ∈ closedBall c (r + R)) : AnalyticAt ℂ F z := by
    apply (hdF.analyticOnNhd hU) z
    change z ≠ 1
    rintro rfl
    have hh := (outer 1 hz).2.1
    norm_num at hh
  have touch (z : ℂ) (hz : z ∈ closedBall c r)
      (w : ℂ) (hw : w ∈ closedBall z R) : w ∈ closedBall c (r + R) := by
    apply mem_closedBall.mpr
    linarith only [dist_triangle w z c, mem_closedBall.mp hw, mem_closedBall.mp hz]
  have hK (z : ℂ) (hz : z ∈ closedBall c r) : ‖deriv (deriv F) z‖ ≤ K := by
    have hd (w : ℂ) (hw : w ∈ closedBall z R) :=
      (hAF w (touch z hz w hw)).differentiableAt
    have hcl : closure (ball z R) ⊆ closedBall z R :=
      closure_minimal ball_subset_closedBall isClosed_closedBall
    have hdc : DiffContOnCl ℂ F (ball z R) :=
      ⟨fun w hw => (hd w (ball_subset_closedBall hw)).differentiableWithinAt,
       fun w hw => (hd w (hcl hw)).continuousAt.continuousWithinAt⟩
    have H := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR hdc
      (fun w hw => hM w (touch z hz w (mem_closedBall.mpr (mem_sphere.mp hw).le)))
    calc
      ‖deriv (deriv F) z‖ = ‖iteratedDeriv 2 F z‖ := by
        rw [show iteratedDeriv 2 F = deriv (iteratedDeriv 1 F) from iteratedDeriv_succ,
          iteratedDeriv_one]
      _ ≤ _ := H
      _ = K := by norm_num [K, Nat.factorial, div_eq_mul_inv] <;> ring
  have hK0 : 0 ≤ K := by dsimp [K, M]; positivity
  have slope (z : ℂ) (hz : z ∈ closedBall c r) :
      ‖deriv F z - deriv F c‖ ≤ K * r := by
    have H := (convex_closedBall c r).norm_image_sub_le_of_norm_deriv_le
      (fun w hw => (hAF w (incl w hw)).deriv.differentiableAt) hK hcB hz
    exact H.trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using mem_closedBall.mp hz) hK0)
  let G (z : ℂ) := F z - (F c + deriv F c * (z - c))
  have dG (z : ℂ) (hz : z ∈ closedBall c r) :
      HasDerivAt G (deriv F z - deriv F c) z := by
    have hd : HasDerivAt F (deriv F z) z :=
      (hAF z (incl z hz)).differentiableAt.hasDerivAt
    have hid : HasDerivAt (fun w : ℂ => w - c) 1 z := (hasDerivAt_id z).sub_const c
    have hm := hid.const_mul (deriv F c)
    rw [mul_one (deriv F c)] at hm
    have ha : HasDerivAt (fun w : ℂ => F c + deriv F c * (w - c)) (deriv F c) z := by
      first
      | exact hm.const_add (F c)
      | have H := (hasDerivAt_const z (F c)).add hm
        rw [zero_add (deriv F c)] at H
        exact H.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))
    exact (hd.sub ha).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun _ => rfl))
  have remB (z : ℂ) (hz : z ∈ closedBall c r) : ‖G z‖ ≤ K * r ^ 2 := by
    have H := (convex_closedBall c r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun w hw => (dG w hw).hasDerivWithinAt) slope hcB hz
    rw [show G c = 0 by simp [G], sub_zero] at H
    calc
      ‖G z‖ ≤ K * r * ‖z - c‖ := H
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using mem_closedBall.mp hz) (mul_nonneg hK0 hr.le)
      _ = _ := by ring
  have hsample : D ≤ A + ‖deriv F c‖ * r + K * r ^ 2 := by
    have h₁ := norm_add_le (G p) (F c + deriv F c * (p - c))
    rw [show G p + (F c + deriv F c * (p - c)) = F p by dsimp only [G]; abel] at h₁
    have h₂ := norm_add_le (F c) (deriv F c * (p - c))
    have hpc : ‖p - c‖ = r := by simpa only [dist_eq_norm] using hp
    rw [norm_mul (deriv F c) (p - c), hpc] at h₂
    linarith only [hFp, h₁, h₂, hFc, remB p hpB]
  have boundary (w : ℂ) (hw : dist w c = r) : b ≤ ‖riemannZeta w‖ := by
    have hwB := mem_closedBall.mpr hw.le
    have hwc : ‖w - c‖ = r := by simpa only [dist_eq_norm] using hw
    have h₁ := norm_sub_le (F w - G w) (F c)
    rw [show F w - G w - F c = deriv F c * (w - c) by dsimp only [G]; abel,
      norm_mul (deriv F c) (w - c), hwc] at h₁
    have h₂ : ‖F w‖ ≤ 3 * ‖riemannZeta w‖ := by
      dsimp only [F]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hg w (incl w hwB)) (norm_nonneg _)
    linarith only [hgap, hsample, h₁, norm_sub_le (F w) (G w), hFc, remB w hwB, h₂]
  have hzc : ‖riemannZeta c‖ < b := by
    have h := hFc.trans_lt hcenter
    change ‖g c * riemannZeta c‖ < ‖g c‖ * b at h
    rw [norm_mul] at h
    by_contra! hle
    exact (not_lt_of_ge (mul_le_mul_of_nonneg_left hle (norm_nonneg _))) h
  have hcl : closure (ball c r) ⊆ closedBall c r :=
    closure_minimal ball_subset_closedBall isClosed_closedBall
  have hstrip (w : ℂ) (hw : w ∈ closure (ball c r)) : 1 / 2 < w.re ∧ w.re < 1 := by
    have h := outer w (incl w (hcl hw))
    exact ⟨h.1, h.2.1⟩
  have hfront (w : ℂ) (hw : w ∈ frontier (ball c r)) : b ≤ ‖riemannZeta w‖ := by
    apply boundary
    apply le_antisymm (mem_closedBall.mp (hcl hw.1))
    apply le_of_not_gt
    intro he
    apply hw.2
    rw [isOpen_ball.interior_eq]
    exact mem_ball.mpr he
  exact notP_of_boundary_gap (U := ball c r) (b := b) (z₀ := c)
    (by first | exact Metric.isBounded_ball | exact?) hstrip (mem_ball_self hr) hzc hfront
```
