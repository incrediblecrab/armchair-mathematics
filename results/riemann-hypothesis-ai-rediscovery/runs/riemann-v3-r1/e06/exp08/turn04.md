```lean
open scoped BigOperators Topology
open Complex Metric Set Filter

theorem cluster_local_logDeriv {f g : ℂ → ℂ} {a : ℂ} {n : ℕ}
    (hg : AnalyticAt ℂ g a) (hg0 : g a ≠ 0)
    (he : f =ᶠ[𝓝 a] (fun w => (w - a)^n * g w)) :
    ∀ᶠ w in 𝓝 a, w ≠ a →
      deriv f w / f w = (n : ℂ) / (w - a) + deriv g w / g w := by
  obtain ⟨U, hU, ho, ha⟩ := mem_nhds_iff.mp he
  filter_upwards [ho.mem_nhds ha, hg.eventually_analyticAt,
    hg.continuousAt.eventually_ne hg0] with w hw haw hn
  intro hwa
  have E : f =ᶠ[𝓝 w] (fun z => (z - a)^n * g z) :=
    Filter.mem_of_superset (ho.mem_nhds hw) hU
  have H := ((((hasDerivAt_id w).sub_const a).pow n).mul
    haw.differentiableAt.hasDerivAt).congr_of_eventuallyEq E
  have hwa' := sub_ne_zero.mpr hwa
  have hv : f w = (w - a)^n * g w := hU hw
  rw [H.deriv, hv]
  cases n <;> simp [id_eq, pow_succ] <;> field_simp [hwa', hn] <;> ring

theorem cluster_circle_principal (c : ℂ) {R : ℝ} (hR : 0 ≤ R)
    (T : Finset ℂ) (hT : ∀ a ∈ T, a ∈ ball c R)
    (m p : ℂ → ℂ) (hp : ∀ w ∈ closedBall c R, DifferentiableAt ℂ p w) :
    circleIntegral (fun w => ∑ a ∈ T, m a * ((w - a)⁻¹ * p w)) c R =
      (2 * (Real.pi : ℂ) * I) * ∑ a ∈ T, m a * p a := by
  classical
  let K (a w : ℂ) := m a * ((w - a)⁻¹ * p w)
  have hk (a : ℂ) (ha : a ∈ ball c R) : ContinuousOn (K a) (sphere c R) := by
    intro w hw
    have hn : w - a ≠ 0 := by
      apply sub_ne_zero.mpr
      rintro rfl
      exact (not_lt_of_ge (mem_sphere.mp hw).ge) (mem_ball.mp ha)
    have hdiff : DifferentiableAt ℂ (fun z : ℂ => z - a) w :=
      (differentiableAt_id.sub_const _)
    have hw' := mem_closedBall.mpr (mem_sphere.mp hw).le
    exact (continuousAt_const.mul ((hdiff.continuousAt.inv₀ hn).mul
      (hp w hw').continuousAt)).continuousWithinAt
  have hi (a : ℂ) (ha : a ∈ ball c R) :
      circleIntegral (K a) c R = (2 * (Real.pi : ℂ) * I) * (m a * p a) := by
    have H := Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      (f := p) (s := (∅ : Set ℂ)) Set.countable_empty ha
      (fun z hz => (hp z hz).continuousAt.continuousWithinAt)
      (fun z hz => hp z (ball_subset_closedBall hz.1))
    simp only [smul_eq_mul] at H
    dsimp only [K]
    rw [circleIntegral.integral_const_mul, H]
    ring
  change circleIntegral (fun w => ∑ a ∈ T, K a w) c R = _
  induction T using Finset.induction_on with
  | empty => simp
  | @insert a T ha ih =>
    have hTa := hT a (Finset.mem_insert_self _ _)
    have ht (j : ℂ) (hj : j ∈ T) := hT j (Finset.mem_insert_of_mem hj)
    have hsum : ContinuousOn (fun w => ∑ j ∈ T, K j w) (sphere c R) := by
      first
      | exact continuousOn_finsetSum _ (fun j hj => hk j (ht j hj))
      | exact continuousOn_finset_sum _ (fun j hj => hk j (ht j hj))
      | fun_prop (disch := exact hk _ (ht _ (by assumption)))
    simp only [Finset.sum_insert ha]
    rw [circleIntegral.integral_add ((hk a hTa).circleIntegrable hR)
      (hsum.circleIntegrable hR), hi a hTa, ih ht, mul_add]

#check AnalyticAt.congr
#check AnalyticAt.eventually_analyticAt
#check AnalyticAt.div
#check AnalyticAt.deriv
#check Finset.sum_erase_add
#check Finset.finite_toSet
#check analyticAt_finsetSum
#check analyticAt_id
```
