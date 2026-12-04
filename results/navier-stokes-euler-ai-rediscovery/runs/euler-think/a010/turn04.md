```lean
namespace MaterialVariation

abbrev X := EuclideanSpace ℝ (Fin 3)

def carried (V : X × ℝ → X) (Φ : ℝ × ℝ → X) (z : ℝ × ℝ) : X :=
  V (Φ z, z.2)

noncomputable def tangent (Φ : ℝ × ℝ → X) (b s : ℝ) : X :=
  fderiv ℝ Φ (b, s) ((1, 0) : ℝ × ℝ)

private theorem time_slice {F : ℝ × ℝ → X} {b t : ℝ}
    (h : DifferentiableAt ℝ F (b, t)) :
    HasDerivAt (fun s => F (b, s)) (fderiv ℝ F (b, t) (0, 1)) t := by
  let k : ℝ → ℝ × ℝ := fun s => (b, s)
  have hk : HasDerivAt k (0, 1) t :=
    (hasDerivAt_const t b).prodMk (hasDerivAt_id t)
  have hf : HasFDerivAt F (fderiv ℝ F (b, t)) (k t) := h.hasFDerivAt
  exact hf.comp_hasDerivAt t hk

private theorem label_slice {F : ℝ × ℝ → X} {b t : ℝ}
    (h : DifferentiableAt ℝ F (b, t)) :
    HasDerivAt (fun r => F (r, t)) (tangent F b t) b := by
  let k : ℝ → ℝ × ℝ := fun r => (r, t)
  have hk : HasDerivAt k (1, 0) b :=
    (hasDerivAt_id b).prodMk (hasDerivAt_const b t)
  have hf : HasFDerivAt F (fderiv ℝ F (b, t)) (k b) := h.hasFDerivAt
  exact hf.comp_hasDerivAt b hk

private theorem tangent_deriv {F : ℝ × ℝ → X} {b t : ℝ}
    (h : ContDiffAt ℝ 2 F (b, t)) :
    HasDerivAt (tangent F b)
      (deriv (fun r : ℝ => fderiv ℝ F (r, t) (0, 1)) b) t := by
  let DF := fderiv ℝ F
  let H := fderiv ℝ DF (b, t)
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ F) (b, t) := by
    first
    | exact h.fderiv_right (by norm_num)
    | exact h.fderiv_right le_rfl
    | fun_prop (disch := norm_num)
    | exact?
  have hd : DifferentiableAt ℝ DF (b, t) := h₁.differentiableAt le_rfl
  have ev (k : ℝ → ℝ × ℝ) (s : ℝ) (w i : ℝ × ℝ)
      (hk : k s = (b, t)) (dk : HasDerivAt k w s) :
      HasDerivAt (fun r => DF (k r) i) (H w i) s := by
    have hf : HasFDerivAt DF H (k s) := by
      rw [hk]
      exact hd.hasFDerivAt
    have d := hf.comp_hasDerivAt s dk
    first
    | exact (ContinuousLinearMap.apply ℝ X i).hasFDerivAt.comp_hasDerivAt s d
    | simpa using d.clm_apply (hasDerivAt_const s i)
  have dl := ev (fun r => (r, t)) b (1, 0) (0, 1) rfl
    ((hasDerivAt_id b).prodMk (hasDerivAt_const b t))
  have dt := ev (fun s => (b, s)) t (0, 1) (1, 0) rfl
    ((hasDerivAt_const t b).prodMk (hasDerivAt_id t))
  have hs : H (1, 0) (0, 1) = H (0, 1) (1, 0) := by
    first
    | exact h.isSymmSndFDerivAt (by norm_num) _ _
    | exact h.isSymmSndFDerivAt _ _
    | have hsym : IsSymmSndFDerivAt ℝ F (b, t) := by
        first | exact h.isSymmSndFDerivAt (by decide) | exact?
      exact hsym _ _
  change HasDerivAt (tangent F b) (deriv (fun r : ℝ => DF (r, t) (0, 1)) b) t
  rw [dl.deriv, hs]
  exact dt

private theorem local_material_acceleration {V : X × ℝ → X} {x : ℝ → X}
    {t : ℝ} {A : X} (hd : DifferentiableAt ℝ V (x t, t))
    (hx : HasDerivAt x (V (x t, t)) t)
    (he : deriv (fun s => V (x t, s)) t +
      fderiv ℝ (fun y => V (y, t)) (x t) (V (x t, t)) = A) :
    HasDerivAt (fun s => V (x s, s)) A t := by
  let D := fderiv ℝ V (x t, t)
  have chain (k : ℝ → X × ℝ) (w : X × ℝ) (hk : k t = (x t, t))
      (dk : HasDerivAt k w t) : HasDerivAt (V ∘ k) (D w) t := by
    have hf : HasFDerivAt V D (k t) := by
      rw [hk]
      exact hd.hasFDerivAt
    exact hf.comp_hasDerivAt t dk
  have path : HasDerivAt (fun s => V (x s, s)) (D (V (x t, t), 1)) t :=
    chain (fun s => (x s, s)) _ rfl (hx.prodMk (hasDerivAt_id t))
  have time : HasDerivAt (fun s => V (x t, s)) (D (0, 1)) t :=
    chain (fun s => (x t, s)) _ rfl
      ((hasDerivAt_const t (x t)).prodMk (hasDerivAt_id t))
  have spaceMap : HasFDerivAt (fun y : X => (y, t))
      ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)) (x t) :=
    (hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const t (x t))
  have space : fderiv ℝ (fun y => V (y, t)) (x t) (V (x t, t)) =
      D (V (x t, t), 0) :=
    DFunLike.congr_fun (hd.hasFDerivAt.comp (x t) spaceMap).fderiv (V (x t, t))
  have split : D (V (x t, t), 1) = D (0, 1) + D (V (x t, t), 0) := by
    rw [← map_add]
    simp
  rw [time.deriv, space] at he
  rwa [split, he] at path

/-- On a smooth material line, its label tangent `q` and the velocity's label
tangent `u` satisfy `q' = u`, `u' = -Hess(p) q`. Only the Euler equation
at the current time on this line is needed; no global solution is assumed. -/
theorem material_line_pressure_jacobi
    {V : X × ℝ → X} {Φ : ℝ × ℝ → X} {p : X → ℝ} {b t : ℝ}
    (hΦ : ∀ r : ℝ, ContDiffAt ℝ 2 Φ (r, t))
    (hV : ∀ r : ℝ, ContDiffAt ℝ 2 V (Φ (r, t), t))
    (hp : DifferentiableAt ℝ (gradient p) (Φ (b, t)))
    (hx : ∀ r : ℝ, HasDerivAt (fun s => Φ (r, s)) (V (Φ (r, t), t)) t)
    (he : ∀ r : ℝ, deriv (fun s => V (Φ (r, t), s)) t +
      fderiv ℝ (fun y => V (y, t)) (Φ (r, t)) (V (Φ (r, t), t)) =
        -gradient p (Φ (r, t))) :
    HasDerivAt (tangent Φ b) (tangent (carried V Φ) b t) t ∧
    HasDerivAt (tangent (carried V Φ) b)
      (-(fderiv ℝ (gradient p) (Φ (b, t)) (tangent Φ b t))) t := by
  have cw (r : ℝ) : ContDiffAt ℝ 2 (carried V Φ) (r, t) := by
    let k : ℝ × ℝ → X × ℝ := fun z => (Φ z, z.2)
    have hs : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => z.2) (r, t) := by fun_prop
    have hk : ContDiffAt ℝ 2 k (r, t) := by
      first | exact (hΦ r).prodMk hs | exact (hΦ r).prod hs
    have hv' : ContDiffAt ℝ 2 V (k (r, t)) := hV r
    exact hv'.comp (r, t) hk
  have dΦ (r : ℝ) : DifferentiableAt ℝ Φ (r, t) :=
    (hΦ r).differentiableAt (by norm_num)
  have dw (r : ℝ) : DifferentiableAt ℝ (carried V Φ) (r, t) :=
    (cw r).differentiableAt (by norm_num)
  have flow_eq : (fun r : ℝ => fderiv ℝ Φ (r, t) (0, 1)) =
      (fun r : ℝ => carried V Φ (r, t)) := by
    funext r
    exact (time_slice (dΦ r)).deriv.symm.trans (hx r).deriv
  have force_eq : (fun r : ℝ => fderiv ℝ (carried V Φ) (r, t) (0, 1)) =
      (fun r : ℝ => -gradient p (Φ (r, t))) := by
    funext r
    have acc := local_material_acceleration (x := fun s => Φ (r, s)) (V := V)
      ((hV r).differentiableAt (by norm_num)) (hx r) (he r)
    exact (time_slice (dw r)).deriv.symm.trans acc.deriv
  constructor
  · have h := tangent_deriv (hΦ b)
    rwa [flow_eq, (label_slice (dw b)).deriv] at h
  · have h := tangent_deriv (cw b)
    have dg : HasDerivAt (fun r => gradient p (Φ (r, t)))
        (fderiv ℝ (gradient p) (Φ (b, t)) (tangent Φ b t)) b :=
      hp.hasFDerivAt.comp_hasDerivAt b (label_slice (dΦ b))
    have dn : HasDerivAt (fun r => -gradient p (Φ (r, t)))
        (-(fderiv ℝ (gradient p) (Φ (b, t)) (tangent Φ b t))) b := dg.neg
    rwa [force_eq, dn.deriv] at h

end MaterialVariation
```
