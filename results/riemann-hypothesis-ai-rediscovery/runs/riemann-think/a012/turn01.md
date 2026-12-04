```lean
open Set Filter
open scoped Topology BigOperators

set_option maxHeartbeats 2400000 in
theorem P_of_dyadic_moebius_mean_square
    (hm : DyadicMeanSquare (fun n : ℕ =>
      ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℝ))) : P := by
  let M (n : ℕ) : ℝ :=
    ∑ k ∈ Finset.range (n + 1), (ArithmeticFunction.moebius k : ℝ)
  let μc (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℂ)
  change DyadicMeanSquare M at hm
  have hM0 : M 0 = 0 := by simp [M]
  have hstep (n : ℕ) : (M (n + 1) : ℂ) = (M n : ℂ) + μc (n + 1) := by
    simp only [M, μc, Finset.sum_range_succ (n := n + 1)] <;> push_cast <;> rfl

  have hright (z : ℂ) (hz : 3 < z.re) :
      dyadicAbel M z * riemannZeta z = 1 := by
    have hz₁ : 1 < z.re := by linarith
    have hz₀ := riemannZeta_ne_zero_of_one_le_re hz₁.le
    have hprod : LSeries μc z * riemannZeta z = 1 := by
      dsimp only [μc]
      first
      | exact LSeries_moebius_mul_riemannZeta hz₁
      | exact?
      | rw [mul_comm]; exact?
      | have hi : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) z =
            (riemannZeta z)⁻¹ := by exact?
        rw [hi, inv_mul_cancel₀ hz₀]
      | have hi : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) z =
            1 / riemannZeta z := by exact?
        rw [hi, div_mul_cancel₀ _ hz₀]
      | have hi : LSeries (1 : ℕ → ℂ) z = riemannZeta z := by exact?
        rw [← hi]
        first | exact? | rw [mul_comm]; exact?
    have hL : Summable (LSeries.term μc z) := by
      by_contra hn
      have he : LSeries μc z = 0 := tsum_eq_zero_of_not_summable hn
      simp [he] at hprod

    let u (n : ℕ) : ℂ := (n : ℂ) ^ (-z)
    let A (n : ℕ) : ℂ := (M n : ℂ) * (u n - u (n + 1))
    have hterm (n : ℕ) : LSeries.term μc z n = μc n * u n := by
      by_cases hn : n = 0
      · subst n
        simp [LSeries.term, μc, u]
      · have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
        simp [LSeries.term, hn, hn', u, Complex.cpow_neg, div_eq_mul_inv]
    have hseries : HasSum (fun n => μc n * u n) (LSeries μc z) := by
      simpa only [← hterm] using
        (hL.hasSum : HasSum (LSeries.term μc z) (LSeries μc z))

    have hpartial (N : ℕ) :
        (∑ n ∈ Finset.range N, A n) + (M N : ℂ) * u N =
          ∑ n ∈ Finset.range (N + 1), μc n * u n := by
      induction N with
      | zero => simp [hM0, μc]
      | succ N ih =>
        rw [Finset.sum_range_succ (f := A), Finset.sum_range_succ (n := N + 1),
          ← ih, hstep]
        dsimp only [A]
        ring
    have hblocks (j : ℕ) :
        (∑ b ∈ Finset.range j, dyadicAbelBlock M b z) =
          ∑ n ∈ Finset.range (2 ^ j), A n := by
      induction j with
      | zero => simp [A, hM0]
      | succ j ih =>
        rw [Finset.sum_range_succ, ih, pow_succ]
        have hle : (2 : ℕ) ^ j ≤ 2 * 2 ^ j := by omega
        have hsplit :
            (∑ n ∈ Finset.range (2 ^ j), A n) +
              (∑ n ∈ Finset.Ico (2 ^ j) (2 * 2 ^ j), A n) =
              ∑ n ∈ Finset.range (2 * 2 ^ j), A n := by
          first | exact Finset.sum_range_add_sum_Ico A hle | exact?
        simpa only [dyadicAbelBlock, A, u, Nat.cast_add, Nat.cast_one,
          Nat.mul_comm ((2 : ℕ) ^ j) 2] using hsplit
    have hid (j : ℕ) :
        (∑ b ∈ Finset.range j, dyadicAbelBlock M b z) =
          (∑ n ∈ Finset.range (2 ^ j + 1), μc n * u n) -
            (M (2 ^ j) : ℂ) * u (2 ^ j) := by
      rw [hblocks, eq_sub_iff_add_eq]
      exact hpartial _

    have hcof : Tendsto (fun j : ℕ => 2 ^ j + 1) atTop atTop := by
      have hp (j : ℕ) : j < (2 : ℕ) ^ j := by
        induction j with
        | zero => decide
        | succ j ih => rw [pow_succ]; omega
      apply Filter.tendsto_atTop.2
      intro b
      filter_upwards [Filter.eventually_ge_atTop b] with j hj
      have := hp j
      omega
    obtain ⟨U, _, hzU, v, hv, hb⟩ :=
      dyadic_local_majorant hm (s := z) (by linarith)
    have hB : Summable (fun b => dyadicAbelBlock M b z) :=
      hv.of_norm_bounded (fun b => hb b z hzU)
    have hlim : Tendsto (fun j => ∑ b ∈ Finset.range j, dyadicAbelBlock M b z)
        atTop (𝓝 (LSeries μc z)) := by
      simp_rw [hid]
      simpa only [Function.comp_def, Pi.sub_apply, u, sub_zero] using
        (hseries.tendsto_sum_nat.comp hcof).sub (dyadic_boundary_decay hm hz)
    have he : dyadicAbel M z = LSeries μc z :=
      tendsto_nhds_unique hB.hasSum.tendsto_sum_nat hlim
    exact (congrArg (fun x : ℂ => x * riemannZeta z) he).trans hprod

  apply P_iff_right_half_strip.mpr
  intro s hl hu hz
  -- Tilt the half-plane through the pole so it contains both s and a point of Re > 3.
  let t : ℝ := if 0 ≤ s.im then -1 else 1
  have ht : t * s.im ≤ 0 := by
    dsimp only [t]
    split_ifs <;> linarith
  have ht₂ : t ^ 2 = 1 := by
    dsimp only [t]
    split_ifs <;> norm_num
  let V := {z : ℂ | 1 / 2 < z.re} ∩ {z : ℂ | z.re + t * z.im < 1}
  have hVo : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (Complex.continuous_re.add (continuous_const.mul Complex.continuous_im))
        continuous_const)
  have hVc : Convex ℝ V := by
    apply Convex.inter
    · apply convex_halfSpace_gt (f := Complex.re)
      constructor <;> intros <;> simp
    · apply convex_halfSpace_lt (f := fun z : ℂ => z.re + t * z.im)
      constructor <;> intros <;> simp [smul_eq_mul, mul_add] <;> ring
  have hsV : s ∈ V := ⟨hl, by change s.re + t * s.im < 1; linarith⟩
  let w : ℂ := ⟨4, -4 * t⟩
  have hw : w ∈ V := by
    constructor
    · change (1 / 2 : ℝ) < 4
      norm_num
    · change 4 + t * (-4 * t) < 1
      nlinarith only [ht₂]
  let F (z : ℂ) := dyadicAbel M z * riemannZeta z
  have hD : DifferentiableOn ℂ (dyadicAbel M) V :=
    (dyadicAbel_diff hm).mono (by intro z hzV; exact hzV.1)
  have hF : DifferentiableOn ℂ F V := by
    apply hD.mul
    intro z hzV
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_riemannZeta
    rintro rfl
    have hh : (1 : ℂ).re + t * (1 : ℂ).im < 1 := hzV.2
    simpa using hh
  have hearly : F =ᶠ[𝓝 w] (fun _ => (1 : ℂ)) := by
    have ho : IsOpen {z : ℂ | 3 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hw₃ : w ∈ {z : ℂ | 3 < z.re} := by change (3 : ℝ) < 4; norm_num
    filter_upwards [ho.mem_nhds hw₃] with z hzr
    exact hright z hzr
  have hevery : EqOn F (fun _ => (1 : ℂ)) V :=
    (hF.analyticOnNhd hVo).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const hVc.isPreconnected hw hearly
  simpa [F, hz] using hevery hsV
```
