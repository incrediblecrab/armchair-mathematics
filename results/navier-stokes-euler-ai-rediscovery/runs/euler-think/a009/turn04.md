```lean
namespace SwirlPlateau

abbrev X := EuclideanSpace ℝ (Fin 3)

def cutoff : ContDiffBump (0 : ℝ) where
  rIn := 4
  rOut := 9
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def potential (f : X → ℝ) (x : X) : ℝ :=
  cutoff (‖x‖ ^ 2) * f x

noncomputable def pair (F : X → ℝ) (i j : Fin 3) (x : X) : X :=
  (fderiv ℝ F x (EuclideanSpace.single j (1 : ℝ))) • EuclideanSpace.single i 1 -
  (fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))) • EuclideanSpace.single j 1

noncomputable def datum (a b : ℝ) : X → X :=
  pair (potential (fun x => (-b / 2) * (x 0 ^ 2 + x 1 ^ 2))) 0 1 +
  pair (potential (fun x => -a * x 0 * x 2)) 0 2 +
  pair (potential (fun x => -a * x 1 * x 2)) 1 2

open Metric

set_option maxHeartbeats 1000000 in
theorem datum_admissible (a b : ℝ) : AdmissibleInit (datum a b) := by
  classical
  have rankTrace (l : X →L[ℝ] ℝ) (e : X) :
      LinearMap.trace ℝ X (l.smulRight e).toLinearMap = l e := by
    change LinearMap.trace ℝ X (l.toLinearMap.smulRight e) = _
    solve
    | simp
    | exact?
    | let B := Module.Free.chooseBasis ℝ X
      rw [LinearMap.trace_eq_matrix_trace ℝ B]
      simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
        LinearMap.smulRight_apply, map_smul, Finsupp.smul_apply, smul_eq_mul]
      simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
        congrArg l (B.sum_repr e)
  have build (f : X → ℝ) (hf : ContDiff ℝ ∞ f) (i j : Fin 3) :
      ContDiff ℝ ∞ (pair (potential f) i j) ∧
      HasCompactSupport (pair (potential f) i j) ∧
      ∀ x, divR (pair (potential f) i j) x = 0 := by
    let F := potential f
    have hn : ContDiff ℝ ∞ (fun y : X => ‖y‖ ^ 2) := by
      first
      | exact contDiff_norm_sq ℝ
      | simp_rw [← real_inner_self_eq_norm_sq]
        first
        | fun_prop
        | exact contDiff_id.inner ℝ contDiff_id
        | exact contDiff_id.inner contDiff_id
        | exact contDiff_inner.comp (contDiff_id.prodMk contDiff_id)
    have hF : ContDiff ℝ ∞ F := (cutoff.contDiff.comp hn).mul hf
    have hFc : HasCompactSupport F := by
      apply (isCompact_closedBall (0 : X) 3).of_isClosed_subset (isClosed_tsupport _)
      refine closure_minimal ?_ isClosed_closedBall
      intro y hy
      by_contra h
      have h3 : ¬ ‖y‖ ≤ 3 := by simpa only [mem_closedBall, dist_zero_right] using h
      have h9 : cutoff.rOut ≤ dist (‖y‖ ^ 2) 0 := by
        change (9 : ℝ) ≤ dist (‖y‖ ^ 2) 0
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)]
        nlinarith [lt_of_not_ge h3, sq_nonneg (‖y‖ - 3)]
      have hz : cutoff (‖y‖ ^ 2) = 0 := by
        first | exact cutoff.zero_of_le_dist h9 | exact?
      exact hy (by simp [F, potential, hz])
    have hd : ContDiff ℝ ∞ (fderiv ℝ F) := by
      first | exact hF.fderiv_right (by simp) | fun_prop (disch := simp) | exact?
    have hdc : HasCompactSupport (fderiv ℝ F) := by
      first | exact hFc.fderiv ℝ | exact hFc.fderiv | exact?
    have hpart (d : X) : ContDiff ℝ ∞ (fun y => fderiv ℝ F y d) :=
      (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp hd
    let ei : X := EuclideanSpace.single i 1
    let ej : X := EuclideanSpace.single j 1
    refine ⟨((hpart ej).smul (contDiff_const (c := ei))).sub
      ((hpart ei).smul (contDiff_const (c := ej))), ?_, ?_⟩
    · apply IsCompact.of_isClosed_subset
        (show IsCompact (tsupport (fderiv ℝ F)) from hdc) (isClosed_tsupport _)
      refine closure_minimal ?_ (isClosed_tsupport _)
      intro y hy
      apply subset_closure
      change fderiv ℝ F y ≠ 0
      intro hz
      exact hy (by change pair F i j y = 0; simp [pair, hz])
    · intro x
      let D := fderiv ℝ (fderiv ℝ F) x
      have evalD (d : X) : HasFDerivAt (fun y => fderiv ℝ F y d) (D.flip d) x :=
        (ContinuousLinearMap.apply ℝ ℝ d).hasFDerivAt.comp x
          ((hd.differentiable (by simp) x).hasFDerivAt)
      have der (d e : X) : HasFDerivAt (fun y => fderiv ℝ F y d • e)
          ((D.flip d).smulRight e) x :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight e).hasFDerivAt.comp x (evalD d)
      have hder : fderiv ℝ (pair F i j) x =
          (D.flip ej).smulRight ei - (D.flip ei).smulRight ej :=
        ((der ej ei).sub (der ei ej)).fderiv
      change LinearMap.trace ℝ X (fderiv ℝ (pair F i j) x).toLinearMap = 0
      rw [hder]
      change LinearMap.trace ℝ X
        (((D.flip ej).smulRight ei).toLinearMap - ((D.flip ei).smulRight ej).toLinearMap) = 0
      rw [map_sub, rankTrace, rankTrace, sub_eq_zero]
      have hsym : IsSymmSndFDerivAt ℝ F x := by
        first | exact hF.contDiffAt.isSymmSndFDerivAt (by simp)
              | exact hF.contDiffAt.isSymmSndFDerivAt (by norm_num)
      exact hsym ei ej
  have coord (i : Fin 3) : ContDiff ℝ ∞ (fun y : X => y i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  obtain ⟨hs₁, hc₁, hz₁⟩ := build
    (fun x => (-b / 2) * (x 0 ^ 2 + x 1 ^ 2))
    (contDiff_const.mul (((coord 0).pow 2).add ((coord 1).pow 2))) 0 1
  obtain ⟨hs₂, hc₂, hz₂⟩ := build (fun x => -a * x 0 * x 2)
    ((contDiff_const.mul (coord 0)).mul (coord 2)) 0 2
  obtain ⟨hs₃, hc₃, hz₃⟩ := build (fun x => -a * x 1 * x 2)
    ((contDiff_const.mul (coord 1)).mul (coord 2)) 1 2
  have hs : ContDiff ℝ ∞ (datum a b) := (hs₁.add hs₂).add hs₃
  have hc : HasCompactSupport (datum a b) := (hc₁.add hc₂).add hc₃
  refine ⟨hs, ?_, ?_⟩
  · have addDiv {v w : X → X} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w) (x : X) :
        divR (v + w) x = divR v x + divR w x := by
      have he := ((hv.differentiable (by simp) x).hasFDerivAt.add
        (hw.differentiable (by simp) x).hasFDerivAt).fderiv
      unfold divR
      rw [he]
      exact map_add (LinearMap.trace ℝ X) _ _
    intro x
    have addZero {v w : X → X} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
        (zv : divR v x = 0) (zw : divR w x = 0) : divR (v + w) x = 0 := by
      rw [addDiv hv hw x, zv, zw, add_zero]
    exact addZero (hs₁.add hs₂) hs₃ (addZero hs₁ hs₂ (hz₁ x) (hz₂ x)) (hz₃ x)
  · intro m K
    have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hd := ContDiff.continuous_iteratedFDeriv hm hs
    let J := iteratedFDeriv ℝ m (datum a b)
    have hJ : HasCompactSupport J := by
      dsimp only [J]
      first | exact hc.iteratedFDeriv ℝ m | exact hc.iteratedFDeriv m | exact?
    let W (x : X) := (1 + ‖x‖) ^ K
    have hW : Continuous W := by
      have hb : Continuous (fun x : X => (1 : ℝ) + ‖x‖) :=
        continuous_const.add continuous_norm
      have hpos (x : X) : 0 < 1 + ‖x‖ := by positivity
      have he : W = fun x : X => Real.exp (Real.log (1 + ‖x‖) * K) := by
        funext x
        exact Real.rpow_def_of_pos (hpos x) K
      rw [he]
      exact Real.continuous_exp.comp
        ((hb.log (fun x => (hpos x).ne')).mul continuous_const)
    have hJc : IsCompact (tsupport J) := hJ
    have hprod : Continuous (fun x => ‖J x‖ * W x) := hd.norm.mul hW
    obtain ⟨C, hC⟩ := (hJc.image hprod).bddAbove
    refine ⟨max C 0, ?_⟩
    intro x
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) K)).mpr
    change ‖J x‖ * W x ≤ max C 0
    by_cases hx : x ∈ tsupport J
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · have hzero : J x = 0 := by
        by_contra hh
        exact hx (subset_closure hh)
      simp [hzero]

end SwirlPlateau
```
