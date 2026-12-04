```lean
open ContDiff MeasureTheory

section

local notation "X" => EuclideanSpace ℝ (Fin 3)

/-- Summing this identity over pairs of orthonormal basis directions and over
velocity components gives the squared `L²` Hessian norm as the squared `L²`
Laplacian norm for smooth compactly supported velocity fields. -/
theorem mixed_hessian_energy_identity
    (u : X → ℝ) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (a b : X) :
    (∫ x : X, ((fderiv ℝ (fun y => (fderiv ℝ u y) a) x) b) ^ 2) =
      ∫ x : X, ((fderiv ℝ (fun y => (fderiv ℝ u y) a) x) a) *
        ((fderiv ℝ (fun y => (fderiv ℝ u y) b) x) b) := by
  let D (d : X) (g : X → ℝ) (x : X) := (fderiv ℝ g x) d
  have hF {g : X → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (fderiv ℝ g) := by
    first | exact hg.fderiv_right (by simp) | fun_prop
  have hs {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (d : X) : ContDiff ℝ ∞ (D d g) :=
    (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp (hF hg)
  have hc {g : X → ℝ} (hg : HasCompactSupport g) (d : X) :
      HasCompactSupport (D d g) := by
    have H : HasCompactSupport (fderiv ℝ g) := by
      first | exact hg.fderiv | exact hg.fderiv ℝ | exact?
    apply IsCompact.of_isClosed_subset H (isClosed_tsupport _)
    apply closure_mono
    intro x hx hz
    apply hx
    change (fderiv ℝ g x) d = 0
    simp [hz]
  have commute {g : X → ℝ} (hg : ContDiff ℝ ∞ g) (c d : X) :
      D c (D d g) = D d (D c g) := by
    funext x
    have he (v w : X) :
        D v (D w g) x = ((fderiv ℝ (fderiv ℝ g) x) v) w := by
      let L : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
      have hd : Differentiable ℝ (fderiv ℝ g) := (hF hg).differentiable (by simp)
      have H := L.hasFDerivAt.comp x (hd x).hasFDerivAt
      exact congrArg (fun M : X →L[ℝ] ℝ => M v) H.fderiv
    rw [he, he]
    exact (hg.contDiffAt.isSymmSndFDerivAt (by simp)) c d
  have hint {g h : X → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
      (hgc : HasCompactSupport g) : Integrable (fun x => g x * h x) := by
    apply (hg.continuous.mul hh.continuous).integrable_of_hasCompactSupport
    apply IsCompact.of_isClosed_subset hgc (isClosed_tsupport _)
    apply closure_mono
    intro x hx hz
    exact hx (by change g x * h x = 0; simp [hz])
  have ibp (d : X) {g h : X → ℝ} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
      (hgc : HasCompactSupport g) (hhc : HasCompactSupport h) :
      (∫ x, D d g x * h x) = -(∫ x, g x * D d h x) := by
    have hdg : Differentiable ℝ g := hg.differentiable (by simp)
    have hdh : Differentiable ℝ h := hh.differentiable (by simp)
    have hfg := hint hg hh hgc
    have hf'g := hint (hs hg d) hh (hc hgc d)
    have hfg' := hint hg (hs hh d) hgc
    have H : (∫ x, g x * (fderiv ℝ h x) d) =
        -(∫ x, (fderiv ℝ g x) d * h x) := by
      first
      | apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable <;> assumption
      | apply integral_mul_fderiv_eq_neg_fderiv_mul <;> assumption
      | exact?
    change (∫ x, (fderiv ℝ g x) d * h x) = -(∫ x, g x * (fderiv ℝ h x) d)
    linarith only [H]
  change (∫ x, (D b (D a u) x) ^ 2) = ∫ x, D a (D a u) x * D b (D b u) x
  calc
    _ = ∫ x, D b (D a u) x * D a (D b u) x := by rw [← commute hu b a]; simp [pow_two]
    _ = -(∫ x, D a u x * D b (D a (D b u)) x) :=
      ibp b (hs hu a) (hs (hs hu b) a) (hc huc a) (hc (hc huc b) a)
    _ = -(∫ x, D a u x * D a (D b (D b u)) x) := by rw [commute (hs hu b) b a]
    _ = _ := (ibp a (hs hu a) (hs (hs hu b) b) (hc huc a) (hc (hc huc b) b)).symm

end
```
