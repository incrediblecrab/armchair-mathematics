```lean
namespace LocalCauchy

open Filter

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev ST := X × ℝ

noncomputable def vortForm (V : ST → X) (z : ST) (a b : X) : ℝ :=
  Inner.inner ℝ (fderiv ℝ V z (a, 0)) b -
    Inner.inner ℝ (fderiv ℝ V z (b, 0)) a

private theorem diffJac {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {z : E} (h : ContDiffAt ℝ 2 f z) :
    DifferentiableAt ℝ (fderiv ℝ f) z := by
  have h₁ : ContDiffAt ℝ 1 (fderiv ℝ f) z := by
    first
    | exact h.fderiv_right (by norm_num)
    | exact h.fderiv (by norm_num)
    | fun_prop
  exact h₁.differentiableAt (by norm_num)

private theorem symmJac {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : E → F} {z : E} (h : ContDiffAt ℝ 2 f z) (u w : E) :
    fderiv ℝ (fderiv ℝ f) z u w = fderiv ℝ (fderiv ℝ f) z w u := by
  first
  | exact h.isSymmSndFDerivAt (by norm_num) u w
  | exact h.isSymmSndFDerivAt (by decide) u w
  | exact h.isSymmSndFDerivAt u w

private theorem applyRate {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : ℝ → E →L[ℝ] F} {u : ℝ → E} {t : ℝ} {L' : E →L[ℝ] F} {u' : E}
    (hL : HasDerivAt L L' t) (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s => L s (u s)) (L t u' + L' (u t)) t := by
  first
  | simpa only [add_comm] using hL.clm_apply hu
  | simpa [add_comm] using (hL.hasFDerivAt.clm_apply hu.hasFDerivAt).hasDerivAt

/-- On a local classical branch, the spatial vorticity two-form evaluated
on two transported tangent vectors has zero material derivative. The pressure
and momentum hypotheses are needed only on the current time slice. -/
theorem material_vortForm_rate
    {V : ST → X} {p : X → ℝ} {x a b : ℝ → X} {t : ℝ}
    (hV : ContDiffAt ℝ 2 V (x t, t)) (hp : ContDiffAt ℝ 2 p (x t))
    (hmom : ∀ᶠ y in nhds (x t), ∀ e : X,
      Inner.inner ℝ (fderiv ℝ V (y, t) (V (y, t), 1)) e = -(fderiv ℝ p y e))
    (hx : HasDerivAt x (V (x t, t)) t)
    (ha : HasDerivAt a (fderiv ℝ V (x t, t) (a t, 0)) t)
    (hb : HasDerivAt b (fderiv ℝ V (x t, t) (b t, 0)) t) :
    HasDerivAt (fun s => vortForm V (x s, s) (a s) (b s)) 0 t := by
  let z : ST := (x t, t)
  let w : ST := (V z, 1)
  let D := fderiv ℝ V
  let H := fderiv ℝ D z
  let K := fderiv ℝ (fderiv ℝ p) (x t)
  let J (u : X) := D z (D z (u, 0), 0) + H (u, 0) w
  have dV : HasFDerivAt V (D z) z := (hV.differentiableAt (by norm_num)).hasFDerivAt
  have dD : HasFDerivAt D H z := (diffJac hV).hasFDerivAt
  have dP : HasFDerivAt (fderiv ℝ p) K (x t) := (diffJac hp).hasFDerivAt
  have dz : HasDerivAt (fun s => (x s, s)) w t := hx.prodMk (hasDerivAt_id t)
  have along {c : ℝ → X} (hc : HasDerivAt c (D z (c t, 0)) t) :
      HasDerivAt (fun s => D (x s, s) (c s, 0)) (J (c t)) t := by
    have h₁ : HasDerivAt (fun s => D (x s, s)) (H w) t :=
      dD.comp_hasDerivAt t dz
    have h₂ : HasDerivAt (fun s => (c s, (0 : ℝ))) (D z (c t, 0), 0) t :=
      hc.prodMk (hasDerivAt_const t (0 : ℝ))
    have hs : H (c t, 0) w = H w (c t, 0) := symmJac hV _ _
    change HasDerivAt _ (D z (D z (c t, 0), 0) + H (c t, 0) w) t
    rw [hs]
    exact applyRate h₁ h₂
  have balance (u e : X) : Inner.inner ℝ (J u) e = -(K u e) := by
    let l (s : ℝ) := x t + s • u
    let k (s : ℝ) : ST := (l s, t)
    have l₀ : l 0 = x t := by simp [l]
    have k₀ : k 0 = z := by simp [k, l₀, z]
    have dl : HasDerivAt l u 0 := by
      simpa [l] using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (x t))
    have dk : HasDerivAt k (u, 0) 0 := dl.prodMk (hasDerivAt_const (0 : ℝ) t)
    have dD₀ : HasFDerivAt D H (k 0) := k₀.symm ▸ dD
    have dV₀ : HasFDerivAt V (D z) (k 0) := by rw [k₀]; exact dV
    have dP₀ : HasFDerivAt (fderiv ℝ p) K (l 0) := by rw [l₀]; exact dP
    have h₁ : HasDerivAt (fun s => D (k s)) (H (u, 0)) 0 :=
      dD₀.comp_hasDerivAt 0 dk
    have h₂ : HasDerivAt (fun s => V (k s)) (D z (u, 0)) 0 :=
      dV₀.comp_hasDerivAt 0 dk
    have h₃ : HasDerivAt (fun s => (V (k s), (1 : ℝ))) (D z (u, 0), 0) 0 :=
      h₂.prodMk (hasDerivAt_const (0 : ℝ) (1 : ℝ))
    have acc : HasDerivAt (fun s => D (k s) (V (k s), 1)) (J u) 0 := by
      simpa only [k₀, J, w] using applyRate h₁ h₃
    have lhs : HasDerivAt (fun s => Inner.inner ℝ (D (k s) (V (k s), 1)) e)
        (Inner.inner ℝ (J u) e) 0 := by
      simpa using HasDerivAt.inner ℝ acc (hasDerivAt_const (0 : ℝ) e)
    have h₄ : HasDerivAt (fun s => fderiv ℝ p (l s)) (K u) 0 :=
      dP₀.comp_hasDerivAt 0 dl
    have rhs : HasDerivAt (fun s => -(fderiv ℝ p (l s) e)) (-(K u e)) 0 := by
      simpa using (applyRate h₄ (hasDerivAt_const (0 : ℝ) e)).neg
    have htend : Tendsto l (nhds 0) (nhds (x t)) := by
      rw [← l₀]
      exact dl.continuousAt
    have heq : (fun s => Inner.inner ℝ (D (k s) (V (k s), 1)) e) =ᶠ[nhds 0]
        (fun s => -(fderiv ℝ p (l s) e)) :=
      (htend.eventually hmom).mono (fun s hs => hs e)
    exact lhs.deriv.symm.trans (heq.deriv_eq.trans rhs.deriv)
  have hJ : Inner.inner ℝ (J (a t)) (b t) = Inner.inner ℝ (J (b t)) (a t) := calc
    _ = -(K (a t) (b t)) := balance _ _
    _ = -(K (b t) (a t)) := congrArg (fun r : ℝ => -r) (symmJac hp _ _)
    _ = _ := (balance _ _).symm
  have hcross : Inner.inner ℝ (D z (a t, 0)) (D z (b t, 0)) =
      Inner.inner ℝ (D z (b t, 0)) (D z (a t, 0)) := real_inner_comm _ _
  have hr := (HasDerivAt.inner ℝ (along ha) hb).sub (HasDerivAt.inner ℝ (along hb) ha)
  convert hr using 1 <;> first | rfl | (rw [hJ, hcross] <;> abel)

end LocalCauchy
```
