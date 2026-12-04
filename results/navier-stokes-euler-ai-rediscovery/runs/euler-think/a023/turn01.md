```lean
open CircleCascade (X)

theorem compact_affine_launch
    (A : X →L[ℝ] X) (hA : LinearMap.trace ℝ X A.toLinearMap = 0) :
    let b := fun s : ℝ => Real.smoothTransition (2 - s)
    let d := deriv b
    let S := fun x : X => Inner.inner ℝ x x
    let Q := fun x : X => Inner.inner ℝ x (A x)
    let B := fun x : X => b (S x) + (2 / 3 : ℝ) * S x * d (S x)
    let C := fun x : X => (2 / 3 : ℝ) * Q x * d (S x)
    let u := fun x : X => B x • A x - C x • x
    AdmissibleInit u ∧ (∀ x, ‖x‖ < 1 → u x = A x) ∧
      (∀ x, 2 < ‖x‖ → u x = 0) := by
  intro b d S Q B C u
  have cb : ContDiff ℝ ∞ b := by
    dsimp only [b]
    first
    | exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
    | fun_prop
  have cd : ContDiff ℝ ∞ d := by
    dsimp only [d]
    first | exact cb.deriv (by simp) | exact cb.deriv | fun_prop
  have cS : ContDiff ℝ ∞ S := by dsimp only [S]; fun_prop
  have cQ : ContDiff ℝ ∞ Q := by dsimp only [Q]; fun_prop
  have cB : ContDiff ℝ ∞ B :=
    (cb.comp cS).add ((contDiff_const.mul cS).mul (cd.comp cS))
  have cC : ContDiff ℝ ∞ C := (contDiff_const.mul cQ).mul (cd.comp cS)
  have cu : ContDiff ℝ ∞ u := (cB.smul A.contDiff).sub (cC.smul contDiff_id)
  have flat {s c : ℝ} (h : b =ᶠ[nhds s] fun _ => c) : b s = c ∧ d s = 0 := by
    refine ⟨h.eq_of_nhds, ?_⟩
    simpa only [d, deriv_const] using h.deriv_eq
  have inner_ball (x : X) (hx : ‖x‖ < 1) : u x = A x := by
    have hs : S x < 1 := by
      rw [show S x = ‖x‖ ^ 2 from real_inner_self_eq_norm_sq x]
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < 1 + ‖x‖ by positivity)]
    have hb : b =ᶠ[nhds (S x)] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds hs] with s h
      exact Real.smoothTransition.one_of_one_le (by linarith only [show s < 1 from h])
    obtain ⟨h₁, h₂⟩ := flat hb
    simp [u, B, C, h₁, h₂]
  have exterior (x : X) (hx : 2 < ‖x‖) : u x = 0 := by
    have hs : 2 < S x := by
      rw [show S x = ‖x‖ ^ 2 from real_inner_self_eq_norm_sq x]
      nlinarith only [mul_pos (sub_pos.mpr hx) (show 0 < ‖x‖ + 2 by positivity)]
    have hb : b =ᶠ[nhds (S x)] fun _ => (0 : ℝ) := by
      filter_upwards [Ioi_mem_nhds hs] with s h
      exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (show 2 < s from h).le)
    obtain ⟨h₁, h₂⟩ := flat hb
    simp [u, B, C, h₁, h₂]
  have compact_u : HasCompactSupport u := by
    change IsCompact (closure (Function.support u))
    apply (isCompact_closedBall (0 : X) 2).of_isClosed_subset isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    have h : 2 < ‖x‖ := by simpa [Metric.mem_closedBall, not_le] using hn
    exact hx (exterior x h)
  refine ⟨⟨cu, ?_, ?_⟩, inner_ball, exterior⟩
  · intro x
    have trOne (l : X →ₗ[ℝ] ℝ) (w : X) :
        LinearMap.trace ℝ X (l.smulRight w) = l w := by
      first | exact LinearMap.trace_smulRight l w | exact?
    have trId : LinearMap.trace ℝ X (LinearMap.id : X →ₗ[ℝ] X) = 3 := by
      simp [LinearMap.trace_id, CircleCascade.X, finrank_euclideanSpace]
    have path (w : X) : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
    have along (f : X → ℝ) (hf : Differentiable ℝ f) (w : X) :
        HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := by
      simpa only [zero_smul, add_zero] using
        (hf (x + (0 : ℝ) • w)).hasFDerivAt.comp_hasDerivAt 0 (path w)
    have ds (w : X) : HasDerivAt (fun t : ℝ => S (x + t • w))
        (2 * Inner.inner ℝ x w) 0 := by
      simpa only [S, zero_smul, add_zero, real_inner_comm w x, two_mul] using
        HasDerivAt.inner ℝ (path w) (path w)
    have dq : HasDerivAt (fun t : ℝ => Q (x + t • x)) (2 * Q x) 0 := by
      have ha : HasDerivAt (fun t : ℝ => A (x + t • x)) (A x) 0 :=
        A.hasFDerivAt.comp_hasDerivAt 0 (path x)
      simpa only [Q, zero_smul, add_zero, two_mul] using
        HasDerivAt.inner ℝ (path x) ha
    have chain (f : ℝ → ℝ) (hf : Differentiable ℝ f) (w : X) :
        HasDerivAt (fun t : ℝ => f (S (x + t • w)))
          (deriv f (S x) * (2 * Inner.inner ℝ x w)) 0 := by
      simpa only [zero_smul, add_zero] using
        (hf (S (x + (0 : ℝ) • w))).hasDerivAt.comp 0 (ds w)
    have db := cb.differentiable (by simp)
    have dd := cd.differentiable (by simp)
    have DB := cB.differentiable (by simp)
    have DC := cC.differentiable (by simp)
    have eb := (along B DB (A x)).unique
      ((chain b db (A x)).add
        (((ds (A x)).const_mul (2 / 3 : ℝ)).mul (chain d dd (A x))))
    have ec := (along C DC x).unique
      ((dq.const_mul (2 / 3 : ℝ)).mul (chain d dd x))
    have ha : HasFDerivAt (fun y => A y) A x := A.hasFDerivAt
    have hv := (((DB x).hasFDerivAt.smul ha).sub
      ((DC x).hasFDerivAt.smul (hasFDerivAt_id x)))
    dsimp only [divR, u]
    rw [hv.fderiv]
    let rB := (fderiv ℝ B x).toLinearMap.smulRight (A x)
    let rC := (fderiv ℝ C x).toLinearMap.smulRight x
    first
    | change LinearMap.trace ℝ X
        ((B x • A.toLinearMap + rB) - (C x • LinearMap.id + rC)) = 0
    | change LinearMap.trace ℝ X
        ((rB + B x • A.toLinearMap) - (rC + C x • LinearMap.id)) = 0
    simp only [rB, rC, map_sub, map_add, map_smul, trOne, hA, trId, smul_eq_mul,
      mul_zero, zero_add, add_zero]
    rw [show (fderiv ℝ B x).toLinearMap (A x) = _ from eb,
      show (fderiv ℝ C x).toLinearMap x = _ from ec]
    simp only [C, Q, S, d, Pi.mul_apply, Function.comp_apply, zero_smul, add_zero] <;> ring
  · intro m K
    let f := iteratedFDeriv ℝ m u
    have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have cf : Continuous f := ContDiff.continuous_iteratedFDeriv hm cu
    have hf : HasCompactSupport f := by
      dsimp only [f]
      first
      | exact compact_u.iteratedFDeriv ℝ m
      | exact compact_u.iteratedFDeriv m
      | apply (show IsCompact (tsupport u) from compact_u).of_isClosed_subset
          (isClosed_tsupport _)
        exact?
      | exact?
    let weight := fun x : X => ‖f x‖ * (1 + ‖x‖) ^ K
    have cw : Continuous weight := by
      apply cf.norm.mul
      fun_prop (disch := intros <;> first | positivity | (left; positivity))
    obtain ⟨M, hM⟩ := ((show IsCompact (tsupport f) from hf).image cw).bddAbove
    refine ⟨max 0 M, ?_⟩
    intro x
    apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) K)).2
    by_cases hx : x ∈ tsupport f
    · exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
    · have hz : f x = 0 := by
        by_contra hn
        exact hx (subset_closure (show x ∈ Function.support f from hn))
      change ‖f x‖ * (1 + ‖x‖) ^ K ≤ max 0 M
      simpa only [hz, norm_zero, zero_mul] using (le_max_left (0 : ℝ) M)
```
