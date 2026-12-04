```lean
namespace RepeatedDivision

theorem analytic_jet {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k g) z := by
  induction k with
  | zero => simpa using hg
  | succ k ih => rw [iteratedDeriv_succ]; exact ih.deriv

theorem jet_deriv {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (k : ℕ) :
    HasDerivAt (iteratedDeriv k g) (iteratedDeriv (k+1) g z) z := by
  rw [iteratedDeriv_succ]
  exact (analytic_jet hg k).differentiableAt.hasDerivAt

theorem linear_factor_jet {g : ℂ → ℂ} (hg : ∀ z, AnalyticAt ℂ g z) (r : ℂ) (k : ℕ) :
    iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) =
      fun w => (w-r)*iteratedDeriv (k+1) g w + ((k : ℂ)+1)*iteratedDeriv k g w := by
  have ht (z : ℂ) : HasDerivAt (fun w : ℂ => w-r) 1 z := by
    simpa using (hasDerivAt_id z).sub_const r
  induction k with
  | zero =>
    funext z
    simp only [Nat.zero_add, iteratedDeriv_one, iteratedDeriv_zero]
    exact ((ht z).mul (hg z).differentiableAt.hasDerivAt).deriv.trans (by push_cast; ring)
  | succ k ih =>
    funext z
    have H := (((ht z).mul (jet_deriv (hg z) (k+1))).add
      ((jet_deriv (hg z) k).const_mul ((k : ℂ)+1))).deriv
    rw [iteratedDeriv_succ (n := k+1), ih]
    exact H.trans (by push_cast; ring)

private theorem integrand_cont {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w)
    (r z : ℂ) (k : ℕ) :
    Continuous (fun t : ℝ => (t : ℂ)^k *
      iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))) := by
  have hf (w : ℂ) : AnalyticAt ℂ (fun x : ℂ => (x-r)*g x) w :=
    (analyticAt_id.sub analyticAt_const).mul (hg w)
  have hj : Continuous (iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w)) :=
    continuous_iff_continuousAt.mpr fun w => (analytic_jet (hf w) _).continuousAt
  have hp : Continuous (fun t : ℝ => r+(t:ℂ)*(z-r)) := by fun_prop
  exact (Complex.continuous_ofReal.pow k).mul (hj.comp hp)

theorem division_integral {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w)
    (r z : ℂ) (k : ℕ) :
    (∫ t : ℝ in 0..1, (t : ℂ)^k *
      iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))) =
      iteratedDeriv k g z := by
  have ha (t : ℂ) : HasDerivAt (fun v : ℂ => r+v*(z-r)) (z-r) t := by
    simpa using (((hasDerivAt_id t).mul_const (z-r)).const_add r)
  have hd (t : ℝ) : HasDerivAt
      (fun u : ℝ => (u:ℂ)^(k+1)*iteratedDeriv k g (r+(u:ℂ)*(z-r)))
      ((t:ℂ)^k*iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))) t := by
    have H := ((hasDerivAt_pow (k+1) (t:ℂ)).mul
      ((jet_deriv (hg _) k).comp (t:ℂ) (ha t))).comp_ofReal
    convert H using 1 <;> first | rfl |
      (rw [linear_factor_jet hg r k]; simp [pow_succ] <;> ring)
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := 1) (fun t _ => hd t) ((integrand_cont hg r z k).intervalIntegrable 0 1)
  simpa [show r+(z-r)=z by ring] using H

theorem division_bound {g : ℂ → ℂ} (hg : ∀ w, AnalyticAt ℂ g w)
    (r z : ℂ) (k : ℕ) (M : ℝ)
    (hM : ∀ t ∈ Set.Icc (0:ℝ) 1,
      ‖iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))‖ ≤ M) :
    ‖iteratedDeriv k g z‖ ≤ M/((k:ℝ)+1) := by
  calc
    _ = ‖∫ t : ℝ in 0..1, (t:ℂ)^k *
        iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w) (r+(t:ℂ)*(z-r))‖ := by
      rw [division_integral hg r z k]
    _ ≤ _ := intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)
    _ ≤ ∫ t : ℝ in 0..1, t^k*M := by
      apply intervalIntegral.integral_mono_on (by norm_num)
        ((integrand_cont hg r z k).norm.intervalIntegrable 0 1)
        (((continuous_id.pow k).mul continuous_const).intervalIntegrable 0 1)
      intro t ht
      simpa [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
        using mul_le_mul_of_nonneg_left (hM t ht) (pow_nonneg ht.1 k)
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_pow]; simp <;> ring

theorem factor_dslope {f : ℂ → ℂ} {r : ℂ} (hr : f r = 0) :
    f = fun z => (z-r)*dslope f r z := by
  funext z
  have h : (z-r) • dslope f r z = f z - f r := by
    first | exact sub_smul_dslope f r z | exact?
  simpa [smul_eq_mul, hr] using h.symm

end RepeatedDivision
```
