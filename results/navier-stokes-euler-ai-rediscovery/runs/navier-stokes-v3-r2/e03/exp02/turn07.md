```lean
private theorem core_halfSq_fderiv (u : V) :
    HasFDerivAt (fun z : V => ‖z‖ ^ 2 / 2) (innerSL ℝ u) u := by
  have h : HasFDerivAt (fun z : V => ‖z‖ ^ 2) ((2 : ℝ) • innerSL ℝ u) u := by
    convert (hasFDerivAt_id (𝕜 := ℝ) u).norm_sq using 1 <;>
      first | rfl | (ext z; simp [two_smul])
  let B : ℝ →L[ℝ] ℝ := (2 : ℝ)⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hh := B.hasFDerivAt.comp u h
  convert hh using 1
  · ext z; simp [B, div_eq_inv_mul]
  · ext z; simp [B]

private theorem core_halfSq_hessian (w : V → V) (hw : ContDiff ℝ ∞ w) (x b : V) :
    (fderiv ℝ (fderiv ℝ (fun y => ‖w y‖ ^ 2 / 2)) x b) b =
      ‖fderiv ℝ w x b‖ ^ 2 + inner ℝ (w x) ((fderiv ℝ (fderiv ℝ w) x b) b) := by
  let D := fderiv ℝ w
  have hd (y : V) := (hw.differentiable (by simp) y).hasFDerivAt
  have hg : fderiv ℝ (fun y => ‖w y‖ ^ 2 / 2) =
      fun y => (innerSL ℝ (w y)).comp (D y) := by
    funext y
    exact ((core_halfSq_fderiv (w y)).comp y (hd y)).fderiv
  have hD : ContDiff ℝ ∞ D := hw.fderiv_right (by simp)
  have hA : HasFDerivAt (fun y => innerSL ℝ (w y)) ((innerSL ℝ).comp (D x)) x :=
    (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).hasFDerivAt.comp x (hd x)
  have hp := hA.clm_comp ((hD.differentiable (by simp) x).hasFDerivAt)
  rw [hg, hp.fderiv]
  change inner ℝ (w x) ((fderiv ℝ D x b) b) + inner ℝ (D x b) (D x b) = _
  rw [real_inner_self_eq_norm_sq, add_comm]

private theorem core_lap_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (w : V → F) (x : V) :
    Δ w x = ∑ i, (fderiv ℝ (fderiv ℝ w) x ((stdOrthonormalBasis ℝ V) i))
      ((stdOrthonormalBasis ℝ V) i) := by
  classical
  simp [Laplacian.laplacian, tensorIteratedFDerivTwo, canonicalCovariantTensor, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

private theorem core_halfSq_lap (w : V → V) (hw : ContDiff ℝ ∞ w) (x : V) :
    (Δ (fun y : V => (‖w y‖ ^ 2 / 2 : ℝ)) : V → ℝ) x =
      (∑ i, ‖fderiv ℝ w x ((stdOrthonormalBasis ℝ V) i)‖ ^ 2) +
        inner ℝ (w x) (Δ w x) := by
  classical
  rw [core_lap_eq, core_lap_eq w]
  simp_rw [core_halfSq_hessian w hw]
  rw [Finset.sum_add_distrib]
  exact congrArg (_ + ·) ((innerSL ℝ (w x)).map_sum _ _).symm

private noncomputable def core_d (b : V) (q : V → ℝ) (x : V) := fderiv ℝ q x b

private theorem core_ds (b : V) {q : V → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (core_d b q) :=
  (ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp (hq.fderiv_right (by simp))

private theorem core_dc (b : V) {q : V → ℝ} (hc : HasCompactSupport q) :
    HasCompactSupport (core_d b q) := by
  refine IsCompact.of_isClosed_subset (hc.fderiv ℝ) (isClosed_tsupport _) ?_
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  apply subset_closure
  intro hz
  exact hx (by simp [core_d, hz])

private theorem core_hi {l z : V → ℝ} (hl : Continuous l) (hz : Continuous z)
    (hlc : HasCompactSupport l) : Integrable (fun x => l x * z x) :=
  (hl.mul hz).integrable_of_hasCompactSupport hlc.mul_right

private theorem core_ibp (q g : V → ℝ) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hg : ContDiff ℝ ∞ g) (b : V) :
    (∫ x, q x * core_d b g x) = -(∫ x, core_d b q x * g x) := by
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
  · exact core_hi (core_ds b hq).continuous hg.continuous (core_dc b hc)
  · exact core_hi hq.continuous (core_ds b hg).continuous hc
  · exact core_hi hq.continuous hg.continuous hc
  · exact fun x _ => hq.differentiable (by simp) x
  · exact fun x _ => hg.differentiable (by simp) x

private theorem core_lap_eq_d (g : V → ℝ) (hg : ContDiff ℝ ∞ g) (x : V) :
    Δ g x = ∑ i, core_d ((stdOrthonormalBasis ℝ V) i)
      (core_d ((stdOrthonormalBasis ℝ V) i) g) x := by
  rw [core_lap_eq]
  apply Finset.sum_congr rfl
  intro i _
  let b := (stdOrthonormalBasis ℝ V) i
  have hd : HasFDerivAt (core_d b g)
      ((ContinuousLinearMap.apply ℝ ℝ b).comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x
      (((hg.fderiv_right (m := ∞) (by simp)).differentiable (by simp)) x).hasFDerivAt
  exact (congrArg (fun L : V →L[ℝ] ℝ => L b) hd.fderiv).symm

private theorem core_test_lap (q g : V → ℝ) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (hg : ContDiff ℝ ∞ g) :
    (∫ x, q x * Δ g x) = ∫ x, Δ q x * g x := by
  classical
  let B := stdOrthonormalBasis ℝ V
  have move (b : V) :
      (∫ x, q x * core_d b (core_d b g) x) = ∫ x, core_d b (core_d b q) x * g x := by
    rw [core_ibp q (core_d b g) hq hc (core_ds b hg) b,
      core_ibp (core_d b q) g (core_ds b hq) (core_dc b hc) hg b, neg_neg]
  simp_rw [core_lap_eq_d g hg, core_lap_eq_d q hq, Finset.mul_sum, Finset.sum_mul]
  calc
    _ = ∑ i, ∫ x, q x * core_d (B i) (core_d (B i) g) x := by
      first | apply integral_finsetSum | apply integral_finset_sum
      intro i _
      exact core_hi hq.continuous (core_ds _ (core_ds _ hg)).continuous hc
    _ = ∑ i, ∫ x, core_d (B i) (core_d (B i) q) x * g x :=
      Finset.sum_congr rfl fun i _ => move (B i)
    _ = _ := by
      symm
      first | apply integral_finsetSum | apply integral_finset_sum
      intro i _
      exact core_hi (core_ds _ (core_ds _ hq)).continuous hg.continuous
        (core_dc _ (core_dc _ hc))

#check LinearMap.trace_eq_matrix_trace
#check LinearMap.toMatrix_apply
#check OrthonormalBasis.repr_apply_apply
#check HasDerivWithinAt.integral_sub
```
