```lean
open scoped Topology

/-- At a zero of order `n + 1`, the Levinson auxiliary function `f + c f'`
has order exactly `n`. Thus a simple zero is not a zero of the auxiliary
function, and a multiple zero loses exactly one order. -/
theorem levinson_aux_order_at_zero {f : ℂ → ℂ} {s c : ℂ} {n : ℕ}
    (hf : AnalyticAt ℂ f s) (hc : c ≠ 0)
    (hn : analyticOrderAt f s = (n + 1 : ℕ)) :
    analyticOrderAt (fun z => f z + c * deriv f z) s = n := by
  have criterion (g : ℂ → ℂ) (k : ℕ) (hg : AnalyticAt ℂ g s) :
      analyticOrderAt g s = k ↔
        ∃ u : ℂ → ℂ, AnalyticAt ℂ u s ∧ u s ≠ 0 ∧
          g =ᶠ[𝓝 s] fun z => (z - s) ^ k • u z := by
    first
    | exact hg.analyticOrderAt_eq_natCast
    | apply analyticOrderAt_eq_natCast <;> assumption
    | apply analyticOrderAt_eq_natCast_iff <;> assumption
    | rw [hg.analyticOrderAt_eq_natCast]
      all_goals simp only [Filter.EventuallyEq, smul_eq_mul, and_assoc, and_left_comm,
        and_comm, eq_comm]
      done
    | exact?
  obtain ⟨u, hu, hu0, hfu⟩ := (criterion f (n + 1) hf).mp hn
  change f =ᶠ[𝓝 s] fun z => (z - s) ^ (n + 1) * u z at hfu
  let v : ℂ → ℂ := fun z => (z - s) * u z +
    c * (((n + 1 : ℕ) : ℂ) * u z + (z - s) * deriv u z)
  have hsub : AnalyticAt ℂ (fun z : ℂ => z - s) s :=
    analyticAt_id.sub analyticAt_const
  have hv : AnalyticAt ℂ v s :=
    (hsub.mul hu).add (analyticAt_const.mul
      ((analyticAt_const.mul hu).add (hsub.mul hu.deriv)))
  have hk : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have hv0 : v s ≠ 0 := by
    simpa only [v, sub_self, zero_mul, zero_add, add_zero] using
      mul_ne_zero hc (mul_ne_zero hk hu0)
  have haux : AnalyticAt ℂ (fun z => f z + c * deriv f z) s :=
    hf.add (analyticAt_const.mul hf.deriv)
  apply (criterion _ n haux).mpr
  refine ⟨v, hv, hv0, ?_⟩
  have hlocal : ∀ᶠ z in 𝓝 s,
      f =ᶠ[𝓝 z] fun w => (w - s) ^ (n + 1) * u w := by
    first
    | exact eventually_eventually_nhds.mpr hfu
    | exact hfu.eventuallyEq_nhds
    | exact?
  have hua : ∀ᶠ z in 𝓝 s, AnalyticAt ℂ u z := by
    first | exact hu.eventually_analyticAt | exact hu.eventually | exact?
  filter_upwards [hlocal, hua] with z hz huz
  change f z + c * deriv f z = (z - s) ^ n * v z
  have hp : HasDerivAt (fun w : ℂ => (w - s) ^ (n + 1))
      (((n + 1 : ℕ) : ℂ) * (z - s) ^ n) z := by
    simpa using (((hasDerivAt_id z).sub_const s).pow (n + 1))
  have hd := (hp.mul huz.differentiableAt.hasDerivAt).congr_of_eventuallyEq hz
  rw [hz.self_of_nhds, hd.deriv]
  simp only [v, pow_succ]
  ring
```
