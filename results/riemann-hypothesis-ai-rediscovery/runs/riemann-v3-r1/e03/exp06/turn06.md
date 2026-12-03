```lean
open Complex Real MeasureTheory Metric Set Filter
open scoped Topology ComplexConjugate

theorem shiftedLi_taylor_scale {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (ball 0 R)) (n : ℕ) :
    (cauchyPowerSeries g 0 R n) (fun _ => (R : ℂ)) =
      (R : ℂ) ^ n * (iteratedDeriv n g 0 / (n.factorial : ℂ)) := by
  let t : ℝ≥0 := ⟨R, hR.le⟩
  let p := cauchyPowerSeries g 0 R
  have hp : HasFPowerSeriesAt g p 0 :=
    (hg.hasFPowerSeriesOnBall (R := t) (show 0 < t from hR)).hasFPowerSeriesAt
  have hdiag : (p n) (fun _ => (R : ℂ)) = (R : ℂ) ^ n • p.coeff n := by
    first | exact p.apply_eq_pow_smul_coeff .. | exact?
  change (p n) _ = _
  rw [hdiag, smul_eq_mul]
  congr 1
  have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply (eq_div_iff hfac).2
  first
  | exact?
  | rw [mul_comm, ← Nat.cast_smul_eq_nsmul]
    exact?
  | change (p n (fun _ => 1)) * (n.factorial : ℂ) = _
    rw [mul_comm, ← smul_eq_mul]
    exact?

theorem shiftedLi_logDeriv_estimate_from_log
    (car : ∀ {g : ℂ → ℂ} {R : ℝ}, 0 < R → DiffContOnCl ℂ g (ball 0 R) →
      (∀ z ∈ sphere (0 : ℂ) R, 0 ≤ (g z).re) → ∀ n : ℕ,
      ‖(R : ℂ) ^ (n + 1) * (iteratedDeriv (n + 1) g 0 / ((n + 1).factorial : ℂ))‖
        ≤ 2 * (g 0).re)
    {X L : ℂ → ℂ} {r M : ℝ} (hr : 0 < r) (hL0 : L 0 = 0)
    (hL : ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt L (deriv X z / X z) z ∧ Complex.exp (L z) = X z)
    (hM : ∀ z ∈ ball (0 : ℂ) r, ‖X z‖ ≤ M) (n : ℕ) :
    r ^ (n + 1) *
        ‖iteratedDeriv n (fun z => deriv X z / X z) 0 / ((n + 1).factorial : ℂ)‖
      ≤ 2 * Real.log M := by
  let g : ℂ → ℂ := fun z => (Real.log M : ℂ) - L z
  have hgd : DifferentiableOn ℂ g (ball 0 r) :=
    differentiableOn_const.sub (fun z hz => (hL z hz).1.differentiableAt.differentiableWithinAt)
  have heq : deriv L =ᶠ[𝓝 (0 : ℂ)] (fun z => deriv X z / X z) :=
    Filter.eventually_of_mem (ball_mem_nhds _ hr) (fun z hz => (hL z hz).1.deriv)
  have hder : iteratedDeriv (n + 1) g 0 =
      -iteratedDeriv n (fun z => deriv X z / X z) 0 := by
    rw [show g = (fun z => (Real.log M : ℂ) - L z) from rfl,
      iteratedDeriv_const_sub (Nat.succ_pos _), iteratedDeriv_neg,
      iteratedDeriv_succ', heq.iteratedDeriv_eq n]
  let A := ‖iteratedDeriv n (fun z => deriv X z / X z) 0 / ((n + 1).factorial : ℂ)‖
  have hinner : Ioo (0 : ℝ) r ⊆ {t : ℝ | t ^ (n + 1) * A ≤ 2 * Real.log M} := by
    intro t ht
    have hc : closure (ball (0 : ℂ) t) ⊆ ball 0 r := by
      rw [closure_ball _ ht.1.ne']
      exact closedBall_subset_ball ht.2
    have hpos (z : ℂ) (hz : z ∈ sphere (0 : ℂ) t) : 0 ≤ (g z).re := by
      have hzr : z ∈ ball (0 : ℂ) r := closedBall_subset_ball ht.2 (sphere_subset_closedBall hz)
      have hh : Real.exp (L z).re ≤ M := by
        rw [← Complex.norm_exp, (hL z hzr).2]
        exact hM z hzr
      have hh' := Real.log_le_log (Real.exp_pos _) hh
      simpa [g, sub_nonneg, Real.log_exp] using hh'
    have h := car ht.1 (hgd.mono hc).diffContOnCl hpos n
    rw [hder, neg_div, norm_mul, norm_pow, norm_neg] at h
    simpa [A, g, hL0, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using h
  have hclosed : IsClosed {t : ℝ | t ^ (n + 1) * A ≤ 2 * Real.log M} :=
    isClosed_le (by fun_prop) continuous_const
  have hcl : r ∈ closure (Ioo (0 : ℝ) r) := by
    rw [closure_Ioo hr.ne']
    exact ⟨hr.le, le_rfl⟩
  exact closure_minimal hinner hclosed hcl

#check Complex.hasSum_taylorSeries_on_ball
#check HasFPowerSeriesAt.eq_formalMultilinearSeries
#check iteratedDeriv_eq_iteratedFDeriv
#check FormalMultilinearSeries.apply_eq_pow_smul_coeff
#find HasFPowerSeriesAt _ _ _ → ∀ n : ℕ, iteratedDeriv n _ _ = _
#find HasFPowerSeriesAt _ _ _ → _ → _ = (iteratedFDeriv ℂ _ _ _) _
#find _ = (cauchyPowerSeries _ _ _ _) _
#find _ → _ → _ = (_ : ℂ) • iteratedDeriv _ _ _
```
