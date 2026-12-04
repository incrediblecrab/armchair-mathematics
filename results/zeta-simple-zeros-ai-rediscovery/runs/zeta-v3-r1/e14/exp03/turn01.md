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
    rw [((ht z).mul (hg z).differentiableAt.hasDerivAt).deriv]
    push_cast
    ring
  | succ k ih =>
    funext z
    have H := (((ht z).mul (jet_deriv (hg z) (k+1))).add
      ((jet_deriv (hg z) k).const_mul ((k : ℂ)+1))).deriv
    calc
      _ = deriv (iteratedDeriv (k+1) (fun w : ℂ => (w-r)*g w)) z := by
        rw [iteratedDeriv_succ (n := k+1)]
      _ = _ := by rw [ih, H]; push_cast; ring

#check HasDerivAt.comp_ofReal
#check Complex.ofRealCLM
#check HasFDerivAt.restrictScalars
#check intervalIntegral.norm_integral_le_integral_norm
#check intervalIntegral.integral_mono_on
#check integral_pow
#check Convex.combo_mem
#check Complex.differentiableAt_dslope
#check AnalyticAt.dslope

end RepeatedDivision
```
