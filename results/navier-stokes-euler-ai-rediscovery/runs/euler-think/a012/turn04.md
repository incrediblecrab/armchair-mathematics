```lean
namespace LocalVorticity

open Filter

abbrev X := EuclideanSpace ℝ (Fin 3)
abbrev Z := X × ℝ

noncomputable def spatial (V : Z → X) (z : Z) : X →L[ℝ] X :=
  (fderiv ℝ V z).comp ((ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ))

noncomputable def vorticityForm (V : Z → X) (z : Z) (a b : X) : ℝ :=
  inner ℝ b (spatial V z a) - inner ℝ a (spatial V z b)

set_option maxHeartbeats 3200000 in
theorem material_vorticity_form_transport
    {V : Z → X} {p : X → ℝ} {x q r : ℝ → X} {t : ℝ} {dq dr : X}
    (hV : ContDiffAt ℝ 2 V (x t, t)) (hp : ContDiffAt ℝ 2 p (x t))
    (he : ∀ᶠ y in nhds (x t),
      fderiv ℝ V (y, t) (V (y, t), 1) = -gradient p y)
    (hx : HasDerivAt x (V (x t, t)) t)
    (hq : HasDerivAt q dq t) (hr : HasDerivAt r dr t) :
    HasDerivAt (fun s => vorticityForm V (x s, s) (q s) (r s))
      (vorticityForm V (x t, t) (dq - spatial V (x t, t) (q t)) (r t) +
       vorticityForm V (x t, t) (q t) (dr - spatial V (x t, t) (r t))) t := by
  let γ : ℝ → Z := fun s => (x s, s)
  let z := γ t
  let A := fderiv ℝ V
  let D := fderiv ℝ A z
  let K := spatial V z
  let B : Z → Z := fun y => (V y, 1)
  let k : X → Z := fun y => (y, t)
  let I := (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)
  have dV : HasFDerivAt V (A z) z :=
    (hV.differentiableAt (by norm_num)).hasFDerivAt
  have smA : ContDiffAt ℝ 1 A z := hV.fderiv_right (by norm_num)
  have dA : HasFDerivAt A D z :=
    (smA.differentiableAt one_ne_zero).hasFDerivAt
  have smP : ContDiffAt ℝ 1 (fderiv ℝ p) (x t) := hp.fderiv_right (by norm_num)
  have dP := (smP.differentiableAt one_ne_zero).hasFDerivAt
  have symV : IsSymmSndFDerivAt ℝ V z := hV.isSymmSndFDerivAt (by norm_num)
  have symP : IsSymmSndFDerivAt ℝ p (x t) := hp.isSymmSndFDerivAt (by norm_num)
  have dB : HasFDerivAt B ((A z).prod (0 : Z →L[ℝ] ℝ)) z :=
    dV.prodMk (hasFDerivAt_const (1 : ℝ) z)
  have dk : HasFDerivAt k I (x t) :=
    (hasFDerivAt_id (x t)).prodMk (hasFDerivAt_const t (x t))
  have dAB := (dA.clm_apply dB).comp (x t) dk
  have test (a b : X) :
      inner ℝ b (D (B z) (a, 0)) + inner ℝ b (K (K a)) =
        -(fderiv ℝ (fderiv ℝ p) (x t) a b) := by
    let l := (InnerProductSpace.toDual ℝ X) b
    have dleft := l.hasFDerivAt.comp (x t) dAB
    have dright := (dP.clm_apply (hasFDerivAt_const b (x t))).neg
    have eqTest : (fun y => -(fderiv ℝ p y b)) =ᶠ[nhds (x t)]
        (fun y => l (A (y, t) (B (y, t)))) := by
      filter_upwards [he] with y hy
      change -(fderiv ℝ p y b) = l (fderiv ℝ V (y, t) (V (y, t), 1))
      rw [hy, map_neg]
      apply congrArg (fun c : ℝ => -c)
      change fderiv ℝ p y b = inner ℝ b (gradient p y)
      rw [real_inner_comm]
      exact (DFunLike.congr_fun
        ((InnerProductSpace.toDual ℝ X).apply_symm_apply (fderiv ℝ p y)) b).symm
    have hv := DFunLike.congr_fun
      ((dleft.congr_of_eventuallyEq eqTest).unique dright) a
    change inner ℝ b (K (K a) + D (a, 0) (B z)) =
      -(fderiv ℝ p (x t) 0 + fderiv ℝ (fderiv ℝ p) (x t) a b) at hv
    rw [inner_add_right, map_zero, zero_add] at hv
    have swap : D (B z) (a, 0) = D (a, 0) (B z) := symV _ _
    rwa [swap, add_comm]
  have hγ : HasDerivAt γ (B z) t := hx.prodMk (hasDerivAt_id t)
  have dline : HasDerivAt (A ∘ γ) (D (B z)) t :=
    (show HasFDerivAt A D (γ t) from dA).comp_hasDerivAt t hγ
  have evol (f : ℝ → X) (u : X) (hf : HasDerivAt f u t) :
      HasDerivAt (fun s => spatial V (γ s) (f s))
        (D (B z) (f t, 0) + K u) t :=
    dline.clm_apply (hf.prodMk (hasDerivAt_const t (0 : ℝ)))
  have pair_rule {a b : ℝ → X} {da db : X}
      (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) :
      HasDerivAt (fun s => inner ℝ (a s) (b s))
        (inner ℝ da (b t) + inner ℝ (a t) db) t := by
    first
    | simpa only [add_comm, real_inner_comm] using (ha.inner ℝ hb)
    | simpa only [add_comm, real_inner_comm] using (ha.inner hb)
    | let L : X →L[ℝ] (X →L[ℝ] ℝ) :=
        (InnerProductSpace.toDual ℝ X).toContinuousLinearEquiv.toContinuousLinearMap
      have hL : HasDerivAt (fun s => L (a s)) (L da) t :=
        L.hasFDerivAt.comp_hasDerivAt t ha
      exact hL.clm_apply hb
  have dot (f g : ℝ → X) (u w : X)
      (hf : HasDerivAt f u t) (hg : HasDerivAt g w t) :
      HasDerivAt (fun s => inner ℝ (g s) (spatial V (γ s) (f s)))
        (inner ℝ w (K (f t)) + inner ℝ (g t) (D (B z) (f t, 0) + K u)) t := by
    have h := pair_rule hg (evol f u hf)
    exact h
  let ω := fun a b : X => inner ℝ b (K a) - inner ℝ a (K b)
  have algebra :
      ω (dq - K (q t)) (r t) + ω (q t) (dr - K (r t)) =
        (inner ℝ dr (K (q t)) + inner ℝ (r t) (D (B z) (q t, 0) + K dq)) -
        (inner ℝ dq (K (r t)) + inner ℝ (q t) (D (B z) (r t, 0) + K dr)) := by
    simp only [ω, map_sub, inner_sub_left, inner_sub_right, inner_add_right]
    linarith only [test (q t) (r t), test (r t) (q t), symP (q t) (r t),
      real_inner_comm (K (q t)) (K (r t))]
  change HasDerivAt (fun s => vorticityForm V (γ s) (q s) (r s))
    (ω (dq - K (q t)) (r t) + ω (q t) (dr - K (r t))) t
  rw [algebra]
  exact (dot q r dq dr hq hr).sub (dot r q dr dq hr hq)

end LocalVorticity
```
