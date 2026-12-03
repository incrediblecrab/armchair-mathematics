```lean
open Set Filter Metric InnerProductSpace
open scoped Topology Laplacian

namespace BalancedScreen

private abbrev X := EuclideanSpace ℝ (Fin 3)

theorem second_along_line {g : X → ℝ} (hg : ContDiff ℝ 2 g) (x v : X) :
    deriv (deriv (fun t : ℝ => g (x + t • v))) 0 =
      (fderiv ℝ (fderiv ℝ g) x v) v := by
  let c : ℝ → X := fun t => x + t • v
  have hc (t : ℝ) : HasDerivAt c v t := by
    simpa [c] using (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
  have h₁ : deriv (fun t => g (c t)) = fun t => fderiv ℝ g (c t) v := by
    funext t
    exact (((hg.differentiable (by norm_num) (c t)).hasFDerivAt).comp_hasDerivAt t
      (hc t)).deriv
  have hg' : ContDiff ℝ 1 (fderiv ℝ g) := hg.fderiv_right (by norm_num)
  have h₂ := ((hg'.differentiable (by norm_num) (c 0)).hasFDerivAt).comp_hasDerivAt 0 (hc 0)
  have h₃ := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp_hasDerivAt 0 h₂
  change deriv (deriv (fun t => g (c t))) 0 = _
  rw [h₁]
  simpa [c, Function.comp_def] using h₃.deriv

theorem nonpos_of_strict_perturbations {H : X → ℝ} (hH : Continuous H)
    (hdec : ∀ a : ℝ, 0 < a → ∃ R : ℝ, ∀ x : X, R ≤ ‖x‖ → H x ≤ a)
    (hp : ∀ R : ℝ, 0 < R → ∃ φ : X → ℝ, Continuous φ ∧
      (∀ x, 0 ≤ φ x) ∧ (∀ x, ‖x‖ ≤ R → φ x ≤ 1) ∧
      ∀ ε : ℝ, 0 < ε → ∀ z : X, ‖z‖ < R →
        ¬ IsLocalMax (fun x => H x + ε * φ x) z) :
    ∀ x, H x ≤ 0 := by
  intro x
  by_contra! hpos
  obtain ⟨r, hr⟩ := hdec (H x / 2) (by linarith)
  let R := max r (‖x‖ + 1)
  have hxR : ‖x‖ < R := lt_of_lt_of_le (by linarith : ‖x‖ < ‖x‖ + 1) (le_max_right ..)
  have hxmem : x ∈ closedBall (0 : X) R := by simpa [mem_closedBall] using hxR.le
  obtain ⟨φ, hφc, hφn, hφb, hstrict⟩ := hp R (lt_of_le_of_lt (norm_nonneg x) hxR)
  let ε := H x / 4
  have hε : 0 < ε := by dsimp [ε]; linarith
  let G := fun y : X => H y + ε * φ y
  have hGc : Continuous G := hH.add (continuous_const.mul hφc)
  obtain ⟨z, hz, hm⟩ := (isCompact_closedBall (0 : X) R).exists_isMaxOn
    ⟨x, hxmem⟩ hGc.continuousOn
  have hxz : G x ≤ G z := by
    first | exact hm hxmem | exact hm x hxmem | exact (isMaxOn_iff.mp hm) x hxmem
  have hzR : ‖z‖ ≤ R := by simpa [mem_closedBall] using hz
  have hin : ‖z‖ < R := by
    by_contra! hout
    have hb := hr z ((le_max_left r (‖x‖ + 1)).trans hout)
    have h₁ := mul_le_mul_of_nonneg_left (hφb z hzR) hε.le
    have h₂ := mul_nonneg hε.le (hφn x)
    dsimp only [G] at hxz
    have hεeq : ε = H x / 4 := rfl
    linarith
  have hopen : ball (0 : X) R ∈ 𝓝 z :=
    isOpen_ball.mem_nhds (by simpa [mem_ball] using hin)
  exact hstrict ε hε z hin (hm.isLocalMax (mem_of_superset hopen ball_subset_closedBall))

example (g : X → ℝ) (x : X) : Δ g x = Δ g x := by
  conv_lhs => unfold Laplacian.laplacian
  trace_state
  rfl

#check EuclideanSpace.norm_eq
#check PiLp.norm_apply_le
#check EuclideanSpace.proj
#check ContinuousLinearMap.apply_apply
#check HasDerivAt.comp_hasDerivAt
#check HasFDerivAt.comp_hasDerivAt
#check OrthonormalBasis.laplacian_eq_sum

end BalancedScreen
```
