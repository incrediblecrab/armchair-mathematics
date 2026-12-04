```lean
open Filter Metric
open scoped Topology

/-- At the transport center `3/2 + iT`, the normalized Taylor coefficient
error from truncating the Dirichlet series after `2^J` terms is at most
`4^k * q^J / (1-q)`, independently of `T`. -/
theorem transported_dirichlet_derivative_error
    (c : ℂ) (hc : 3 / 2 ≤ c.re) (J k : ℕ) :
    let q := (2 : ℝ) ^ (-(1 / 4 : ℝ))
    let D := fun w : ℂ => ∑ n ∈ Finset.range (2 ^ J),
      ((n : ℂ) + 1) ^ (-w)
    ‖iteratedDeriv k (fun w => riemannZeta w - D w) c‖ ≤
      (k.factorial : ℝ) * (q ^ J / (1 - q)) / (1 / 4 : ℝ) ^ k := by
  intro q D
  let term (n : ℕ) (w : ℂ) := ((n : ℂ) + 1) ^ (-w)
  let S (j : ℕ) (w : ℂ) := ∑ n ∈ Finset.range (2 ^ j), term n w
  have hq : q < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hq0 : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have estimate (w : ℂ) (hw : 5 / 4 ≤ w.re) :
      ‖riemannZeta w - S J w‖ ≤ q ^ J / (1 - q) := by
    have hw1 : 1 < w.re := by linarith
    have hz : riemannZeta w = ∑' n : ℕ, 1 / ((n : ℂ) + 1) ^ w := by
      first
      | exact zeta_eq_tsum_one_div_nat_add_one_cpow hw1
      | exact riemannZeta_eq_tsum_one_div_nat_add_one_cpow hw1
      | exact?
      | have h0 : riemannZeta w = ∑' n : ℕ, 1 / (n : ℂ) ^ w := by
          first | exact zeta_eq_tsum_one_div_nat_cpow hw1 | exact?
        have hs : Summable (fun n : ℕ => 1 / (n : ℂ) ^ w) := by
          by_contra hn
          exact riemannZeta_ne_zero_of_one_le_re hw1.le
            (h0.trans (tsum_eq_zero_of_not_summable hn))
        have hne : w ≠ 0 := by rintro rfl; norm_num at hw1
        rw [h0]
        simpa [Complex.zero_cpow hne] using (hs.sum_add_tsum_nat_add 1).symm
    have hval : riemannZeta w = ∑' n : ℕ, term n w := by
      simpa only [term, Complex.cpow_neg, one_div] using hz
    have hs : Summable (fun n => term n w) := by
      by_contra hn
      exact riemannZeta_ne_zero_of_one_le_re hw1.le
        (hval.trans (tsum_eq_zero_of_not_summable hn))
    have block (j : ℕ) : ‖S (j + 1) w - S j w‖ ≤ q ^ j := by
      let X : ℕ := 2 ^ j
      have hX : 0 < (X : ℝ) := by dsimp [X]; positivity
      have he : S (j + 1) w - S j w =
          ∑ n ∈ Finset.range X, term (X + n) w := by
        change (∑ n ∈ Finset.range (2 ^ (j + 1)), term n w) -
          (∑ n ∈ Finset.range X, term n w) = _
        rw [show (2 : ℕ) ^ (j + 1) = X + X by
          dsimp only [X]; rw [pow_succ]; omega, Finset.sum_range_add] <;> abel
      have ht (n : ℕ) : ‖term (X + n) w‖ ≤ (X : ℝ) ^ (-(5 / 4 : ℝ)) := by
        let y : ℝ := ((X + n : ℕ) : ℝ) + 1
        have hy : 1 ≤ y := by dsimp [y]; linarith [Nat.cast_nonneg (α := ℝ) n]
        have hxy : (X : ℝ) ≤ y := by
          dsimp [y]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
        calc
          ‖term (X + n) w‖ = y ^ (-w.re) := by
            simpa [term, y] using Complex.norm_cpow_eq_rpow_re_of_pos
              (lt_of_lt_of_le zero_lt_one hy) (-w)
          _ ≤ y ^ (-(5 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hy (by linarith)
          _ ≤ _ := Real.rpow_le_rpow_of_nonpos hX hxy (by norm_num)
      rw [he]
      calc
        _ ≤ ∑ n ∈ Finset.range X, ‖term (X + n) w‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ Finset.range X, (X : ℝ) ^ (-(5 / 4 : ℝ)) :=
          Finset.sum_le_sum (fun n _ => ht n)
        _ = (X : ℝ) * (X : ℝ) ^ (-(5 / 4 : ℝ)) := by simp [nsmul_eq_mul]
        _ = (X : ℝ) ^ ((1 : ℝ) + -(5 / 4 : ℝ)) := by
          rw [Real.rpow_add hX, Real.rpow_one]
        _ = q ^ j := by
          rw [show (1 : ℝ) + -(5 / 4 : ℝ) = -(1 / 4 : ℝ) by norm_num]
          simpa [X, q] using dyadic_rpow_two j (-(1 / 4 : ℝ))
    have partial_bd (n : ℕ) :
        ‖S (J + n) w - S J w‖ ≤ (q ^ J - q ^ (J + n)) / (1 - q) := by
      induction n with
      | zero => simp
      | succ n ih =>
        change ‖S (J + n + 1) w - S J w‖ ≤ (q ^ J - q ^ (J + n + 1)) / (1 - q)
        calc
          _ ≤ ‖S (J + n + 1) w - S (J + n) w‖ + ‖S (J + n) w - S J w‖ := by
            simpa only [dist_eq_norm] using dist_triangle (S (J+n+1) w) (S (J+n) w) (S J w)
          _ ≤ q ^ (J + n) + (q ^ J - q ^ (J + n)) / (1 - q) := add_le_add (block _) ih
          _ = _ := by
            rw [pow_succ q (J + n)]
            field_simp [sub_ne_zero.mpr hq.ne'] <;> ring
    have ht : Tendsto (fun n : ℕ => (2 : ℕ) ^ (J + n)) atTop atTop := by
      have grow (m : ℕ) : m + 1 ≤ (2 : ℕ) ^ m := by
        induction m with
        | zero => decide
        | succ m ih => rw [pow_succ]; omega
      apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop b] with n hn
      exact le_trans (by omega : b ≤ J + n + 1) (grow _)
    have hlim : Tendsto (fun n : ℕ => S (J + n) w) atTop (𝓝 (riemannZeta w)) := by
      rw [hval]
      exact hs.hasSum.tendsto_sum_nat.comp ht
    apply le_of_tendsto_of_tendsto' ((hlim.sub (tendsto_const_nhds (x := S J w))).norm)
      (tendsto_const_nhds (x := q ^ J / (1 - q)))
    intro n
    exact (partial_bd n).trans (div_le_div_of_nonneg_right
      (sub_le_self _ (pow_nonneg hq0 _)) (sub_pos.mpr hq).le)
  have hre (w : ℂ) (hw : w ∈ closedBall c (1 / 4)) : 5 / 4 ≤ w.re := by
    have hb := mem_closedBall.mp hw
    rw [dist_eq_norm] at hb
    have h := (abs_le.mp ((Complex.abs_re_le_norm (w - c)).trans hb)).1
    rw [Complex.sub_re] at h
    linarith
  have hterm (n : ℕ) : Differentiable ℂ (term n) := by
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
    simp only [term, Complex.cpow_def_of_ne_zero hn]
    fun_prop
  have hD : Differentiable ℂ D := by
    change Differentiable ℂ (fun w => ∑ n ∈ Finset.range (2 ^ J), term n w)
    first
    | exact Differentiable.fun_sum (fun n _ => hterm n)
    | exact Differentiable.sum (fun n _ => hterm n)
    | fun_prop (disch := exact hterm _)
  let F := fun w => riemannZeta w - D w
  have hd (w : ℂ) (hw : w ∈ closedBall c (1 / 4)) : DifferentiableAt ℂ F w := by
    have hne : w ≠ 1 := by
      rintro rfl
      have h := hre 1 hw
      norm_num at h
    exact (differentiableAt_riemannZeta hne).sub (hD w)
  have hf : DiffContOnCl ℂ F (ball c (1 / 4)) := by
    refine ⟨fun w hw => (hd w (ball_subset_closedBall hw)).differentiableWithinAt, ?_⟩
    intro w hw
    exact (hd w ((closure_minimal ball_subset_closedBall isClosed_closedBall) hw)).continuousAt.continuousWithinAt
  have hM (w : ℂ) (hw : w ∈ sphere c (1 / 4)) : ‖F w‖ ≤ q ^ J / (1 - q) :=
    estimate w (hre w (mem_closedBall.mpr (mem_sphere.mp hw).le))
  change ‖iteratedDeriv k F c‖ ≤ _
  convert Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (show (0 : ℝ) < 1 / 4 by norm_num) hf hM using 1 <;> ring
```
