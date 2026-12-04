```lean
open Set Metric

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
    have hd := (hAF z (incl z hz)).differentiableAt.hasDerivAt
    simpa only [G, id_eq, mul_one, zero_add] using
      hd.sub ((hasDerivAt_const z (F c)).add
        (((hasDerivAt_id z).sub_const c).const_mul (deriv F c)))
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
    rw [norm_mul, ← dist_eq_norm, hp] at h₂
    linarith only [hFp, h₁, h₂, hFc, remB p hpB]
  have boundary (w : ℂ) (hw : dist w c = r) : b ≤ ‖riemannZeta w‖ := by
    have hwB := mem_closedBall.mpr hw.le
    have h₁ := norm_sub_le (F w - G w) (F c)
    rw [show F w - G w - F c = deriv F c * (w - c) by dsimp only [G]; abel,
      norm_mul, ← dist_eq_norm, hw] at h₁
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
  apply notP_of_boundary_gap (U := ball c r) (b := b) (z₀ := c)
    (by first | exact Metric.isBounded_ball | exact?) _ (mem_ball_self hr) hzc
  · intro w hw
    have h := outer w (incl w (hcl hw))
    exact ⟨h.1, h.2.1⟩
  · intro w hw
    apply boundary
    apply le_antisymm (mem_closedBall.mp (hcl hw.1))
    apply le_of_not_gt
    intro he
    apply hw.2
    rw [isOpen_ball.interior_eq]
    exact mem_ball.mpr he
```
