```lean
namespace KelvinSeed

noncomputable section

abbrev X := HalvingAction.X

private def e (i : Fin 3) : X :=
  (EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)) i

private def dual (w : X) : X →L[ℝ] ℝ := InnerProductSpace.toDual ℝ X w

private def rot : X →L[ℝ] X :=
  (dual (e 0)).smulRight (e 1) - (dual (e 1)).smulRight (e 0)

private def bump : ContDiffBump (0 : ℝ) := ⟨2, 4, by norm_num, by norm_num⟩

private def cutoff (x : X) : ℝ := bump (Inner.inner ℝ x x)

def datum (x : X) : X := cutoff x • rot x

def circle (t : ℝ) : X := Real.cos t • e 0 + Real.sin t • e 1

private def tangent (t : ℝ) : X := Real.cos t • e 1 - Real.sin t • e 0

private theorem basis_inner (i j : Fin 3) :
    Inner.inner ℝ (e i) (e j) = if i = j then 1 else 0 := by
  have ho : Orthonormal ℝ e := (EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)).orthonormal
  exact orthonormal_iff_ite.mp ho i j

private theorem datum_circle (t : ℝ) : datum (circle t) = tangent t := by
  have hq : Inner.inner ℝ (circle t) (circle t) = 1 := by
    simp [circle, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, basis_inner] <;> nlinarith only [Real.sin_sq_add_cos_sq t]
  have hin : (1 : ℝ) ∈ Metric.closedBall 0 bump.rIn := by
    norm_num [Metric.mem_closedBall, Real.dist_eq, bump]
  have h1 : bump (1 : ℝ) = 1 := by
    first | exact bump.one_of_mem_closedBall hin | exact bump.eq_one_of_mem_closedBall hin
  rw [datum, cutoff, hq, h1, one_smul]
  change Inner.inner ℝ (e 0) (circle t) • e 1 -
    Inner.inner ℝ (e 1) (circle t) • e 0 = tangent t
  simp [circle, tangent, inner_add_right, real_inner_smul_right, basis_inner]

/-- The initial material loop is closed and carries circulation exactly `2π`. -/
theorem launch_circulation :
    circle (2 * Real.pi) = circle 0 ∧
    (∀ t, HasDerivAt circle (datum (circle t)) t) ∧
    (∫ t in 0..2 * Real.pi, Inner.inner ℝ (datum (circle t)) (deriv circle t)) =
      2 * Real.pi := by
  have dc (t : ℝ) : HasDerivAt circle (tangent t) t := by
    convert ((Real.hasDerivAt_cos t).smul_const (e 0)).add
      ((Real.hasDerivAt_sin t).smul_const (e 1)) using 1 <;>
      first | rfl | simp [tangent, sub_eq_add_neg, neg_smul, add_comm]
  refine ⟨by simp [circle], fun t => (datum_circle t).symm ▸ dc t, ?_⟩
  calc
    _ = ∫ _t in 0..2 * Real.pi, (1 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro t _
      rw [datum_circle t, (dc t).deriv]
      simp [tangent, inner_sub_left, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, basis_inner] <;> nlinarith only [Real.sin_sq_add_cos_sq t]
    _ = _ := by simp

private theorem cutoff_smooth : ContDiff ℝ ∞ cutoff := by
  have hb : ContDiff ℝ ∞ (fun s : ℝ => bump s) := bump.contDiff
  have hq : ContDiff ℝ ∞ (fun x : X => Inner.inner ℝ x x) := by fun_prop
  exact hb.comp hq

private theorem rank_trace (c : X →L[ℝ] ℝ) (w : X) :
    LinearMap.trace ℝ X (c.smulRight w).toLinearMap = c w := by
  change LinearMap.trace ℝ X (c.toLinearMap.smulRight w) = c w
  first
  | exact LinearMap.trace_smulRight _ _
  | solve | simp
  | let B := (EuclideanSpace.basisFun (ι := Fin 3) (𝕜 := ℝ)).toBasis
    calc
      _ = (LinearMap.toMatrix B B (c.toLinearMap.smulRight w)).trace := by
        apply LinearMap.trace_eq_matrix_trace
      _ = ∑ i, B.repr w i * c (B i) := by
        simp [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, mul_comm]
      _ = c (∑ i, B.repr w i • B i) := by simp
      _ = c w := by rw [B.sum_repr]

private theorem datum_div (x : X) : divR datum x = 0 := by
  have tr : LinearMap.trace ℝ X rot.toLinearMap = 0 := by
    change LinearMap.trace ℝ X (((dual (e 0)).smulRight (e 1)).toLinearMap -
      ((dual (e 1)).smulRight (e 0)).toLinearMap) = 0
    rw [map_sub, rank_trace, rank_trace]
    change Inner.inner ℝ (e 0) (e 1) - Inner.inner ℝ (e 1) (e 0) = 0
    simp [basis_inner]
  have orth : Inner.inner ℝ x (rot x) = 0 := by
    change Inner.inner ℝ x (Inner.inner ℝ (e 0) x • e 1 -
      Inner.inner ℝ (e 1) x • e 0) = 0
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_comm x (e 0), real_inner_comm x (e 1)]
    ring
  have hx := (cutoff_smooth.differentiable (by simp) x).hasFDerivAt
  have ann : fderiv ℝ cutoff x (rot x) = 0 := by
    let L := fun s : ℝ => x + s • rot x
    have h0 : L 0 = x := by simp [L]
    have line : HasDerivAt L (rot x) 0 := by
      simpa [L] using (((hasDerivAt_id (0 : ℝ)).smul_const (rot x)).const_add x)
    have dq : HasDerivAt (fun s => Inner.inner ℝ (L s) (L s)) 0 0 := by
      simpa only [h0, real_inner_comm (rot x) x, orth, add_zero] using
        HasDerivAt.inner ℝ line line
    have hb : ContDiff ℝ ∞ (fun s : ℝ => bump s) := bump.contDiff
    have db := (hb.differentiable (by simp) (Inner.inner ℝ (L 0) (L 0))).hasDerivAt
    have d₁ : HasDerivAt (fun s => cutoff (L s)) 0 0 := by
      simpa only [mul_zero, zero_mul] using db.comp 0 dq
    have hL : HasFDerivAt cutoff (fderiv ℝ cutoff x) (L 0) := h0.symm ▸ hx
    exact (hL.comp_hasDerivAt 0 line).unique d₁
  have hd : HasFDerivAt datum
      (cutoff x • rot + (fderiv ℝ cutoff x).smulRight (rot x)) x := by
    first | exact hx.smul rot.hasFDerivAt | simpa only [add_comm] using hx.smul rot.hasFDerivAt
  rw [divR, hd.fderiv]
  change LinearMap.trace ℝ X (cutoff x • rot.toLinearMap +
    ((fderiv ℝ cutoff x).smulRight (rot x)).toLinearMap) = 0
  simp only [map_add, map_smul, tr, smul_zero, zero_add, rank_trace, ann]

/-- A compactly supported solenoidal datum for `launch_circulation`. -/
theorem datum_admissible : AdmissibleInit datum := by
  have hs : ContDiff ℝ ∞ datum := cutoff_smooth.smul rot.contDiff
  refine ⟨hs, datum_div, ?_⟩
  let B := Metric.closedBall (0 : X) 4
  have hc : IsCompact B := isCompact_closedBall _ _
  have hcl : IsClosed B := Metric.isClosed_closedBall
  have outside (y : X) (hy : y ∉ B) : datum y = 0 := by
    have hr : 4 < ‖y‖ := by simpa [B, Metric.mem_closedBall, not_le] using hy
    have hdist : bump.rOut ≤ dist (Inner.inner ℝ y y) 0 := by
      change (4 : ℝ) ≤ _
      rw [real_inner_self_eq_norm_sq, Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
      nlinarith only [hr, sq_nonneg (‖y‖ - 2)]
    have hz : bump (Inner.inner ℝ y y) = 0 := by
      first
      | exact bump.zero_of_le_dist hdist
      | exact bump.eq_zero_of_le_dist hdist
      | apply Function.notMem_support.mp
        rw [bump.support_eq]
        exact not_lt.mpr hdist
    simp [datum, cutoff, hz]
  intro m K
  let f := fun x : X => ‖iteratedFDeriv ℝ m datum x‖ * (1 + ‖x‖) ^ K
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have cd := ContDiff.continuous_iteratedFDeriv hm hs
  have cw : Continuous (fun x : X => (1 + ‖x‖) ^ K) := by fun_prop (disch := positivity)
  have cf : Continuous f := cd.norm.mul cw
  obtain ⟨y, _, hmax⟩ := hc.exists_isMaxOn (show B.Nonempty from ⟨0, by simp [B]⟩)
    cf.continuousOn
  refine ⟨f y, fun x => (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) K)).2 ?_⟩
  change f x ≤ f y
  by_cases hx : x ∈ B
  · first | exact hmax hx | exact hmax x hx | exact (isMaxOn_iff.mp hmax) x hx
  · have he : datum =ᶠ[nhds x] (fun _ : X => (0 : X)) := by
      filter_upwards [hcl.isOpen_compl.mem_nhds hx] with z hz
      exact outside z hz
    have hd : iteratedFDeriv ℝ m datum x = iteratedFDeriv ℝ m (fun _ : X => (0 : X)) x := by
      first
      | exact he.iteratedFDeriv_eq m
      | exact he.iteratedFDeriv_eq ℝ m
      | exact (he.iteratedFDeriv ℝ m).eq_of_nhds
      | exact (he.iteratedFDeriv m).eq_of_nhds
      | exact?
    have hz : ‖iteratedFDeriv ℝ m datum x‖ = 0 := by
      rw [hd]
      first | solve | simp | cases m <;> simp [norm_iteratedFDeriv_zero]
    calc
      f x = 0 := by simp only [f, hz, zero_mul]
      _ ≤ f y := by dsimp only [f]; positivity

end

end KelvinSeed
```
