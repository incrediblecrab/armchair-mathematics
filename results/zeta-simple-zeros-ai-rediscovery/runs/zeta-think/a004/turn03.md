```lean
open Filter Complex Set
open scoped Topology

theorem logDeriv_principal_part_of_analyticOrderAt
    {f : ℂ → ℂ} {p : ℂ} {m : ℕ}
    (hf : AnalyticAt ℂ f p) (hm : analyticOrderAt f p = m) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R p ∧
      (fun z => deriv f z / f z) =ᶠ[𝓝[≠] p]
        (fun z => (m : ℂ) / (z - p) + R z) := by
  obtain ⟨g, hg, hg₀, hfg⟩ : ∃ g : ℂ → ℂ,
      AnalyticAt ℂ g p ∧ g p ≠ 0 ∧
        f =ᶠ[𝓝 p] (fun z => (z - p) ^ m * g z) := by
    first
    | exact hf.analyticOrderAt_eq_natCast.mp hm
    | exact (hf.analyticOrderAt_eq_natCast _).mp hm
    | exact (analyticOrderAt_eq_natCast hf).mp hm
    | exact (analyticOrderAt_eq_natCast _ _).mp hm
    | exact analyticOrderAt_eq_natCast.mp hm
    | exact?
  refine ⟨fun z => deriv g z / g z, hg.deriv.div hg hg₀, ?_⟩
  have hloc : ∀ᶠ z in 𝓝 p, f =ᶠ[𝓝 z] (fun w => (w - p) ^ m * g w) := by
    first | exact hfg.eventually_nhds | exact eventually_eventually_nhds.mpr hfg
  have hag : ∀ᶠ z in 𝓝 p, AnalyticAt ℂ g z := by
    first | exact hg.eventually_analyticAt | exact isOpen_setOf_analyticAt.mem_nhds hg | exact?
  have hng : ∀ᶠ z in 𝓝 p, g z ≠ 0 := hg.continuousAt.eventually_ne hg₀
  filter_upwards [self_mem_nhdsWithin, hloc.filter_mono nhdsWithin_le_nhds,
    hag.filter_mono nhdsWithin_le_nhds, hng.filter_mono nhdsWithin_le_nhds]
    with z hzp heq hzAnalytic hzNonzero
  have hz : z - p ≠ 0 := sub_ne_zero.mpr (show z ≠ p from hzp)
  have hid : HasDerivAt (fun w : ℂ => w - p) 1 z := by
    simpa using (hasDerivAt_id z).sub_const p
  have hd : deriv (fun w => (w - p) ^ m * g w) z =
      (m : ℂ) * (z - p) ^ (m - 1) * g z + (z - p) ^ m * deriv g z := by
    have e : ((fun w : ℂ => w - p) ^ m) * g = (fun w => (w - p) ^ m * g w) := by
      funext w
      simp only [Pi.mul_apply, Pi.pow_apply]
    rw [← e]
    simpa [mul_comm, mul_left_comm, mul_assoc, add_comm] using
      ((hid.pow m).mul hzAnalytic.differentiableAt.hasDerivAt).deriv
  have hv : f z = (z - p) ^ m * g z := heq.self_of_nhds
  change deriv f z / f z = (m : ℂ) / (z - p) + deriv g z / g z
  rw [heq.deriv_eq, hd, hv]
  cases m with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one, pow_succ, Nat.cast_succ]
    field_simp [hz, hzNonzero, pow_ne_zero k hz] <;> ring
```
