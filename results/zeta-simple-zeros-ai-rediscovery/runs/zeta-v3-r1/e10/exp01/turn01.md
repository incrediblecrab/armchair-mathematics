```lean
namespace OrderSelector

open Filter Topology
open scoped ComplexConjugate

#check Filter.EventuallyEq.deriv
#check Filter.EventuallyEq.deriv_eq
#check Filter.EventuallyEq.analyticAt_iff
#check AnalyticAt.congr
#check AnalyticAt.eventually_analyticAt
#check iteratedDeriv_succ
#check AnalyticAt.iteratedDeriv
#check AnalyticAt.analyticOrderAt_eq_natCast
#check analyticOrderAt_eq_natCast
#check analyticOrderAt_congr
#check AnalyticAt.conj_conj
#check DifferentiableAt.conj_conj
#check HasDerivAt.conj_conj
#check Complex.differentiableAt_conj_conj
#check Complex.conj_ofReal
#check Complex.mul_conj
#check Complex.sq_norm
#check Complex.analyticAt_iff_eventually_differentiableAt
#check Filter.EventuallyEq.comp_tendsto
#check Real.tendsto_arctan_atTop
#check MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
#check MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg
#check MeasureTheory.integral_comp_abs

theorem peel_one {r : ℂ} {g : ℂ → ℂ} (n : ℕ) (hg : AnalyticAt ℂ g r)
    (hu : g r ≠ 0) :
    ∃ b : ℂ → ℂ, AnalyticAt ℂ b r ∧ b r ≠ 0 ∧
      deriv (fun z : ℂ => (z-r)^(n+1)*g z) =ᶠ[𝓝 r]
        fun z => (z-r)^n*b z := by
  let b := fun z : ℂ => ((n : ℂ)+1)*g z + (z-r)*deriv g z
  have ht : AnalyticAt ℂ (fun z : ℂ => z-r) r := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℂ (fun _ : ℂ => (n : ℂ)+1) r := analyticAt_const
  have hc0 : (n : ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  refine ⟨b, (hc.mul hg).add (ht.mul hg.deriv), ?_, ?_⟩
  · simpa [b] using mul_ne_zero hc0 hu
  · have ha : ∀ᶠ z in 𝓝 r, AnalyticAt ℂ g z := by
      first | exact hg.eventually_analyticAt | exact isOpen_analyticAt.mem_nhds hg
    filter_upwards [ha] with z hz
    have hd : HasDerivAt (fun w : ℂ => w-r) 1 z := by
      simpa using (hasDerivAt_id z).sub_const r
    calc
      _ = _ := ((hd.pow (n+1)).mul hz.differentiableAt.hasDerivAt).deriv
      _ = _ := by simp [b, pow_succ] <;> ring

theorem selector_arithmetic (m : ℕ) :
    (2*m : ℤ) - 2*(2*((m-1 : ℕ) : ℤ)) + 2*((m-2 : ℕ) : ℤ) =
      if m = 1 then 2 else 0 := by
  split_ifs <;> omega

end OrderSelector
```
