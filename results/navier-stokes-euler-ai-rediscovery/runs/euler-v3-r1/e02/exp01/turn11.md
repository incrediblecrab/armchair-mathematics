```lean
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace

namespace Shrink
abbrev X := EuclideanSpace ℝ (Fin 3)
noncomputable abbrev basis := EuclideanSpace.basisFun (Fin 3) ℝ
noncomputable abbrev e (i : Fin 3) : X := basis i
noncomputable abbrev entry (i j : Fin 3) : (X →L[ℝ] X) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ X (e j))
noncomputable def curlOp : (X →L[ℝ] X) →L[ℝ] X :=
  (entry 2 1 - entry 1 2).smulRight (e 0) +
  (entry 0 2 - entry 2 0).smulRight (e 1) +
  (entry 1 0 - entry 0 1).smulRight (e 2)
noncomputable def vort (U : X → X) : X → X := fun x => curlOp (fderiv ℝ U x)

theorem curlOp_apply (A : X →L[ℝ] X) :
    curlOp A = ((A (e 1)) 2 - (A (e 2)) 1) • e 0 +
      ((A (e 2)) 0 - (A (e 0)) 2) • e 1 +
      ((A (e 0)) 1 - (A (e 1)) 0) • e 2 := rfl

theorem decompose (z : X) : z 0 • e 0 + z 1 • e 1 + z 2 • e 2 = z := by
  simpa only [Fin.sum_univ_three, EuclideanSpace.basisFun_repr, basis, e, add_assoc]
    using basis.sum_repr z

theorem apply_coord (A : X →L[ℝ] X) (v : X) (i : Fin 3) :
    (A v) i = v 0 * (A (e 0)) i + v 1 * (A (e 1)) i + v 2 * (A (e 2)) i := by
  conv_lhs => arg 1; rw [← decompose v]
  simp [map_add, map_smul]

theorem e_coord (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [e, basis, EuclideanSpace.basisFun_apply]

set_option maxHeartbeats 600000 in
theorem curl_square (A : X →L[ℝ] X) (ht : (A (e 0)) 0 + (A (e 1)) 1 + (A (e 2)) 2 = 0) :
    curlOp (A.comp A) = -A (curlOp A) := by
  rw [curlOp_apply, curlOp_apply]
  simp only [map_add, map_smul, ContinuousLinearMap.comp_apply]
  ext i
  simp only [e, basis, EuclideanSpace.basisFun_apply] at ht
  fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, e_coord, smul_eq_mul,
      apply_coord A (A (e _))] <;> norm_num
  · linear_combination ((A (EuclideanSpace.single 1 1)) 2 - (A (EuclideanSpace.single 2 1)) 1) * ht
  · linear_combination ((A (EuclideanSpace.single 2 1)) 0 - (A (EuclideanSpace.single 0 1)) 2) * ht
  · linear_combination ((A (EuclideanSpace.single 0 1)) 1 - (A (EuclideanSpace.single 1 1)) 0) * ht

noncomputable def gradOp : (X →L[ℝ] ℝ) →L[ℝ] X :=
  (ContinuousLinearMap.apply ℝ ℝ (e 0)).smulRight (e 0) +
  (ContinuousLinearMap.apply ℝ ℝ (e 1)).smulRight (e 1) +
  (ContinuousLinearMap.apply ℝ ℝ (e 2)).smulRight (e 2)

theorem gradOp_coord (L : X →L[ℝ] ℝ) (i : Fin 3) : gradOp L i = L (e i) := by
  change (L (e 0) • e 0 + L (e 1) • e 1 + L (e 2) • e 2) i = _
  fin_cases i <;> simp [PiLp.add_apply, PiLp.smul_apply]

theorem grad_eq (p : X → ℝ) : gradient p = gradOp ∘ fderiv ℝ p := by
  funext x
  ext i
  change (gradient p x) i = gradOp (fderiv ℝ p x) i
  rw [gradOp_coord, ← inner_gradient_left, real_inner_comm]
  exact ((basis.repr_apply_apply (gradient p x) i).symm.trans
    (EuclideanSpace.basisFun_repr (Fin 3) ℝ (gradient p x) i)).symm

theorem curl_grad {p : X → ℝ} (hp : ContDiff ℝ ∞ p) (x : X) :
    curlOp (fderiv ℝ (gradient p) x) = 0 := by
  have H : ContDiff ℝ ∞ (fderiv ℝ p) := hp.fderiv_right (by simp)
  have D := gradOp.hasFDerivAt.comp x ((H.differentiable (by simp) x).hasFDerivAt)
  have S := hp.contDiffAt (x := x) |>.isSymmSndFDerivAt (by simp)
  rw [grad_eq, D.fderiv, curlOp_apply]
  simp only [ContinuousLinearMap.comp_apply, gradOp_coord]
  rw [S.eq (e 1) (e 2), S.eq (e 2) (e 0), S.eq (e 0) (e 1)]
  simp

theorem vort_deriv {U : X → X} (h : ContDiff ℝ ∞ U) (x v : X) :
    fderiv ℝ (vort U) x v = curlOp (fderiv ℝ (fderiv ℝ U) x v) := by
  have H : ContDiff ℝ ∞ (fderiv ℝ U) := h.fderiv_right (by simp)
  have D := curlOp.hasFDerivAt.comp x ((H.differentiable (by simp) x).hasFDerivAt)
  exact congrArg (fun L : X →L[ℝ] X => L v) D.fderiv

theorem profile_transport {U : X → X} {p : X → ℝ} {a b : ℝ} (hab : a + b = 1)
    (hu : ContDiff ℝ ∞ U) (hp : ContDiff ℝ ∞ p)
    (ht : ∀ x, (fderiv ℝ U x (e 0)) 0 + (fderiv ℝ U x (e 1)) 1 + (fderiv ℝ U x (e 2)) 2 = 0)
    (heq : ∀ x, a • U x + fderiv ℝ U x (b • x + U x) = -gradient p x)
    (x : X) : fderiv ℝ (vort U) x (b • x + U x) = fderiv ℝ U x (vort U x) - vort U x := by
  let A := fderiv ℝ U x
  let T := fderiv ℝ (fderiv ℝ U) x
  let B := b • x + U x
  have hU := (hu.differentiable (by simp) x).hasFDerivAt
  have hD : ContDiff ℝ ∞ (fderiv ℝ U) := hu.fderiv_right (by simp)
  have hB := ((hasFDerivAt_id x).const_smul b).add hU
  have hL := (hU.const_smul a).add (((hD.differentiable (by simp) x).hasFDerivAt).clm_apply hB)
  have D : HasFDerivAt (fun y => -gradient p y)
      (a • A + (A.comp (b • ContinuousLinearMap.id ℝ X + A) + T.flip B)) x := by
    rw [← funext heq]
    exact hL
  have hmap := D.neg.fderiv
  change fderiv ℝ (- -(gradient p)) x =
      -(a • A + (A.comp (b • ContinuousLinearMap.id ℝ X + A) + T.flip B)) at hmap
  rw [neg_neg] at hmap
  have hc : A.comp (b • ContinuousLinearMap.id ℝ X + A) = b • A + A.comp A := by
    ext z : 1
    simp
  have hs : T.flip B = T B := by
    ext z : 1
    exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq z B
  have h := curl_grad hp x
  rw [hmap, hc, hs, map_neg, map_add, map_add, map_add, map_smul, map_smul, curl_square A (ht x)] at h
  have hsum : a • curlOp A + b • curlOp A = curlOp A := by rw [← add_smul, hab, one_smul]
  rw [vort_deriv hu]
  change curlOp (T B) = A (curlOp A) - curlOp A
  linear_combination (norm := abel) -h - hsum

noncomputable def ansatz (a b : ℝ) (U : X → X) (x : X) (t : ℝ) : X :=
  (1 - t) ^ (-a) • U ((1 - t) ^ (-b) • x)

theorem ansatz_time {U : X → X} (hu : Differentiable ℝ U) (a b : ℝ) (x : X) :
    HasDerivAt (ansatz a b U x) (a • U x + fderiv ℝ U x (b • x)) 0 := by
  have hpow (z : ℝ) : HasDerivAt (fun t : ℝ => (1-t) ^ (-z)) z 0 := by
    have d := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (0 : ℝ))
    have R := (Real.hasDerivAt_rpow_const (x := 1 - (0 : ℝ)) (p := -z)
      (Or.inl (by norm_num))).comp 0 d
    simpa [Function.comp_def] using R
  have H := (hpow b).smul_const x
  have Hu := (hu x).hasFDerivAt
  have Hux : HasDerivAt (fun t : ℝ => U ((1-t) ^ (-b) • x)) (fderiv ℝ U x (b • x)) 0 := by
    apply HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (1-t) ^ (-b) • x) 0 _ H
    simpa using Hu
  simpa [ansatz, add_comm] using (hpow a).smul Hux

theorem ansatz_profile {U : X → X} (hu : Differentiable ℝ U) (a b : ℝ) {p : X → ℝ}
    (h : ∀ x, derivWithin (ansatz a b U x) (Ici 0) 0 +
      fderiv ℝ (fun y => ansatz a b U y 0) x (ansatz a b U x 0) = -gradient p x) :
    ∀ x, a • U x + fderiv ℝ U x (b • x + U x) = -gradient p x := by
  intro x
  have H := h x
  rw [(ansatz_time hu a b x).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)] at H
  simpa [ansatz, map_add, add_assoc] using H

end Shrink
```
