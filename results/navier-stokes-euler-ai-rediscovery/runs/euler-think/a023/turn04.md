```lean
section

open CircleCascade (X)

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

private theorem launch_trace_rank_one (l : X →ₗ[ℝ] ℝ) (w : X) :
    LinearMap.trace ℝ X (l.smulRight w) = l w :=
  LinearMap.trace_smulRight l w

private theorem launch_divR (A : X →L[ℝ] X)
    (hA : LinearMap.trace ℝ X A.toLinearMap = 0)
    {B C : X → ℝ} {x : X}
    (hB : DifferentiableAt ℝ B x) (hC : DifferentiableAt ℝ C x) :
    divR (fun y => B y • A y - C y • y) x =
      fderiv ℝ B x (A x) - (fderiv ℝ C x x + 3 * C x) := by
  have trId : LinearMap.trace ℝ X (LinearMap.id : X →ₗ[ℝ] X) = 3 := by
    simp [LinearMap.trace_id, CircleCascade.X, finrank_euclideanSpace]
  have ha : HasFDerivAt (fun y : X => A y) A x := A.hasFDerivAt
  have hv := (hB.hasFDerivAt.smul ha).sub
    (hC.hasFDerivAt.smul (hasFDerivAt_id x))
  refine (congrArg (fun M : X →L[ℝ] X => LinearMap.trace ℝ X M.toLinearMap)
    hv.fderiv).trans ?_
  let rB := (fderiv ℝ B x).toLinearMap.smulRight (A x)
  let rC := (fderiv ℝ C x).toLinearMap.smulRight x
  change LinearMap.trace ℝ X
    ((B x • A.toLinearMap + rB) - (C x • LinearMap.id + rC)) = _
  simp only [rB, rC, map_sub, map_add, map_smul, launch_trace_rank_one, hA, trId,
    smul_eq_mul, mul_zero, zero_add]
  change (fderiv ℝ B x) (A x) - (C x * 3 + (fderiv ℝ C x) x) =
    (fderiv ℝ B x) (A x) - ((fderiv ℝ C x) x + 3 * C x)
  ring

private theorem launch_decay {u : X → X} (cu : ContDiff ℝ ∞ u)
    (hu : HasCompactSupport u) (m : ℕ) (K : ℝ) :
    ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u x‖ ≤ C / (1 + ‖x‖) ^ K := by
  let f := iteratedFDeriv ℝ m u
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have cf : Continuous f := ContDiff.continuous_iteratedFDeriv hm cu
  have hf : HasCompactSupport f := hu.iteratedFDeriv m
  let weight := fun x : X => ‖f x‖ * (1 + ‖x‖) ^ K
  have cw : Continuous weight := by
    apply cf.norm.mul
    have base : Continuous (fun x : X => 1 + ‖x‖) := continuous_const.add continuous_norm
    exact base.rpow_const (fun x => Or.inl (ne_of_gt (by positivity)))
  obtain ⟨M, hM⟩ := ((show IsCompact (tsupport f) from hf).image cw).bddAbove
  refine ⟨max 0 M, fun x => ?_⟩
  apply (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) K)).2
  change weight x ≤ max 0 M
  by_cases hx : x ∈ tsupport f
  · exact (hM ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  · have hz : f x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support f from hn))
    simpa only [weight, hz, norm_zero, zero_mul] using (le_max_left (0 : ℝ) M)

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
    exact Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have cd : ContDiff ℝ ∞ d := by
    dsimp only [d]
    first | exact cb.deriv (by simp) | exact cb.deriv | fun_prop
  have innerSmooth (g : X → X) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun x : X => Inner.inner ℝ x (g x)) := by
    have hi : ContDiff ℝ ∞ (id : X → X) := contDiff_id
    exact ContDiff.inner ℝ hi hg
  have cS : ContDiff ℝ ∞ S := innerSmooth id contDiff_id
  have cQ : ContDiff ℝ ∞ Q := innerSmooth A A.contDiff
  have cB : ContDiff ℝ ∞ B :=
    (cb.comp cS).add ((contDiff_const.mul cS).mul (cd.comp cS))
  have cC : ContDiff ℝ ∞ C := (contDiff_const.mul cQ).mul (cd.comp cS)
  have cu : ContDiff ℝ ∞ u := (cB.smul A.contDiff).sub (cC.smul contDiff_id)
  have flat {s c : ℝ} (h : b =ᶠ[nhds s] fun _ => c) : b s = c ∧ d s = 0 := by
    refine ⟨h.eq_of_nhds, ?_⟩
    simpa only [d, deriv_const] using h.deriv_eq
  have inside (x : X) (hx : ‖x‖ < 1) : u x = A x := by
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
  refine ⟨⟨cu, ?_, launch_decay cu compact_u⟩, inside, exterior⟩
  intro x
  have DB := cB.differentiable (by simp)
  have DC := cC.differentiable (by simp)
  change divR (fun y => B y • A y - C y • y) x = 0
  rw [launch_divR A hA (DB x) (DC x)]
  have path (w : X) : HasDerivAt (fun t : ℝ => x + t • w) w 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x)
  have along (f : X → ℝ) (hf : DifferentiableAt ℝ f x) (w : X) :
      HasDerivAt (fun t : ℝ => f (x + t • w)) (fderiv ℝ f x w) 0 := by
    let k := fun t : ℝ => x + t • w
    have hk : k 0 = x := by simp [k]
    have hfk : HasFDerivAt f (fderiv ℝ f x) (k 0) := by
      rw [hk]
      exact hf.hasFDerivAt
    exact hfk.comp_hasDerivAt 0 (show HasDerivAt k w 0 from path w)
  have ds (w : X) : HasDerivAt (fun t : ℝ => S (x + t • w))
      (2 * Inner.inner ℝ x w) 0 := by
    simpa only [S, zero_smul, add_zero, real_inner_comm w x, two_mul] using
      HasDerivAt.inner ℝ (path w) (path w)
  have dq : HasDerivAt (fun t : ℝ => Q (x + t • x)) (2 * Q x) 0 := by
    have ha : HasDerivAt (fun t : ℝ => A (x + t • x)) (A x) 0 :=
      A.hasFDerivAt.comp_hasDerivAt 0 (path x)
    simpa only [Q, zero_smul, add_zero, two_mul] using HasDerivAt.inner ℝ (path x) ha
  have chain (f : ℝ → ℝ) (hf : Differentiable ℝ f) (w : X) :
      HasDerivAt (fun t : ℝ => f (S (x + t • w)))
        (deriv f (S x) * (2 * Inner.inner ℝ x w)) 0 := by
    let k := fun t : ℝ => S (x + t • w)
    have hk : k 0 = S x := by simp [k]
    have hfk : HasDerivAt f (deriv f (S x)) (k 0) := by
      rw [hk]
      exact (hf (S x)).hasDerivAt
    exact hfk.comp 0 (show HasDerivAt k (2 * Inner.inner ℝ x w) 0 from ds w)
  have db := cb.differentiable (by simp)
  have dd := cd.differentiable (by simp)
  have eb := (along B (DB x) (A x)).unique
    ((chain b db (A x)).add
      (((ds (A x)).const_mul (2 / 3 : ℝ)).mul (chain d dd (A x))))
  have ec := (along C (DC x) x).unique
    ((dq.const_mul (2 / 3 : ℝ)).mul (chain d dd x))
  rw [eb, ec]
  simp only [C, Q, S, d, zero_smul, add_zero]
  ring

theorem compact_spinning_strain_launch :
    ∃ u : X → X, AdmissibleInit u ∧ (∀ x, 2 < ‖x‖ → u x = 0) ∧
      ∀ x, ‖x‖ < 1 →
        u x 0 = -(x 0 / 2) - x 1 ∧ u x 1 = x 0 - x 1 / 2 ∧
        u x 2 = x 2 ∧ CircleCascade.axial x (u x) = (x 0)^2 + (x 1)^2 := by
  let c₀ : X := WithLp.toLp 2 ![-(1/2 : ℝ), 1, 0]
  let c₁ : X := WithLp.toLp 2 ![(-1 : ℝ), -(1/2), 0]
  let c₂ : X := WithLp.toLp 2 ![(0 : ℝ), 0, 1]
  let pr (i : Fin 3) : X →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) i
  let A : X →L[ℝ] X := (pr 0).smulRight c₀ + (pr 1).smulRight c₁ + (pr 2).smulRight c₂
  have tr : LinearMap.trace ℝ X A.toLinearMap = 0 := by
    change LinearMap.trace ℝ X
      ((pr 0).toLinearMap.smulRight c₀ + (pr 1).toLinearMap.smulRight c₁ +
        (pr 2).toLinearMap.smulRight c₂) = 0
    simp only [map_add, launch_trace_rank_one]
    change -(1/2 : ℝ) + -(1/2) + 1 = 0
    norm_num
  have localized : ∃ u : X → X, AdmissibleInit u ∧ (∀ x, 2 < ‖x‖ → u x = 0) ∧
      ∀ x, ‖x‖ < 1 → u x = A x := by
    obtain ⟨hu, core, exterior⟩ := compact_affine_launch A tr
    exact ⟨_, hu, exterior, core⟩
  obtain ⟨u, hu, exterior, core⟩ := localized
  refine ⟨u, hu, exterior, fun x hx => ?_⟩
  rw [core x hx]
  have h₀ : A x 0 = -(x 0 / 2) - x 1 := by
    change x 0 * -(1/2 : ℝ) + x 1 * (-1) + x 2 * 0 = _
    ring
  have h₁ : A x 1 = x 0 - x 1 / 2 := by
    change x 0 * 1 + x 1 * -(1/2 : ℝ) + x 2 * 0 = _
    ring
  have h₂ : A x 2 = x 2 := by
    change x 0 * 0 + x 1 * 0 + x 2 * 1 = _
    ring
  refine ⟨h₀, h₁, h₂, ?_⟩
  unfold CircleCascade.axial
  rw [h₀, h₁]
  ring

theorem spinning_strain_material_work
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X}
    (cx : ContinuousOn x (Icc 0 1))
    (hx : ∀ t ∈ Ioo 0 1, HasDerivAt x (v (x t) t) t)
    (launch₀ : u₀ (x 0) 0 = -(x 0 0 / 2) - x 0 1)
    (launch₁ : u₀ (x 0) 1 = x 0 0 - x 0 1 / 2) (k : ℝ) :
    let w := fun t => v (x t) t
    let a := fun t => -gradient (p · t) (x t)
    let work := fun t : ℝ =>
      2 * (1 - t) * ((w t 0)^2 + (w t 1)^2 + x t 0 * a t 0 + x t 1 * a t 1) -
        2 * k * CircleCascade.axial (x t) (a t)
    IntervalIntegrable work volume 0 1 →
      (∫ t in (0 : ℝ)..1, work t) + k^2 * ((w 1 0)^2 + (w 1 1)^2) =
        2 * k * ((x 0 0)^2 + (x 0 1)^2) +
          (x 1 0 - k * w 1 1)^2 + (x 1 1 + k * w 1 0)^2 := by
  intro w a work hi
  let F := fun t : ℝ =>
    ((x t 0)^2 + (x t 1)^2) + 2 * (1 - t) * (x t 0 * w t 0 + x t 1 * w t 1) -
      2 * k * CircleCascade.axial (x t) (w t)
  let path := fun t : ℝ => (x t, t)
  have cp : ContinuousOn path (Icc 0 1) := cx.prodMk continuousOn_id
  have mp : MapsTo path (Icc 0 1) (univ ×ˢ Ici 0) := fun _ h => ⟨mem_univ _, h.1⟩
  have cw : ContinuousOn w (Icc 0 1) := hs.v_smooth.continuousOn.comp cp mp
  have cc {f : ℝ → X} (cf : ContinuousOn f (Icc 0 1)) (i : Fin 3) :
      ContinuousOn (fun t => f t i) (Icc 0 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn cf
  have cF : ContinuousOn F (Icc 0 1) := by
    have cq := ((cc cx 0).pow 2).add ((cc cx 1).pow 2)
    have cr := ((cc cx 0).mul (cc cw 0)).add ((cc cx 1).mul (cc cw 1))
    have cL := ((cc cx 0).mul (cc cw 1)).sub ((cc cx 1).mul (cc cw 0))
    have cm : ContinuousOn (fun t : ℝ => 2 * (1 - t)) (Icc 0 1) :=
      continuousOn_const.mul (continuousOn_const.sub continuousOn_id)
    exact (cq.add (cm.mul cr)).sub (continuousOn_const.mul cL)
  have dF (s : ℝ) (ht : s ∈ Ioo 0 1) : HasDerivAt F (work s) s := by
    have hw : HasDerivAt w (a s) s := CircleCascade.material_acceleration hs ht.1 (hx s ht)
    have coord {f : ℝ → X} {z : X} (hd : HasDerivAt f z s) (i : Fin 3) :
        HasDerivAt (fun t => f t i) (z i) s :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt s hd
    have dx (i : Fin 3) : HasDerivAt (fun t => x t i) (w s i) s := coord (hx s ht) i
    have dw (i : Fin 3) := coord hw i
    have dq := ((dx 0).pow 2).add ((dx 1).pow 2)
    have dr := ((dx 0).mul (dw 0)).add ((dx 1).mul (dw 1))
    have dl : HasDerivAt (fun t => CircleCascade.axial (x t) (w t))
        (CircleCascade.axial (x s) (a s)) s :=
      CircleCascade.material_angular_momentum hs ht.1 (hx s ht)
    have dc : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) s := by
      convert (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (2 : ℝ))
        using 1 <;> first | rfl | norm_num
    convert (dq.add (dc.mul dr)).sub (dl.const_mul (2 * k)) using 1 <;>
      first | rfl | (dsimp [work] <;> ring)
  have hr (s : ℝ) (ht : s ∈ Ioo 0 1) : HasDerivWithinAt F (work s) (Ioi s) s :=
    (dF s ht).hasDerivWithinAt
  have he : (∫ t in (0 : ℝ)..1, work t) = F 1 - F 0 := by
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one cF hr hi
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one cF dF hi
    | apply intervalIntegral.integral_eq_sub_of_hasDeriv_right <;>
        first | exact hi | simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using cF
              | simpa using hr
    | exact?
  have w₀ : w 0 0 = -(x 0 0 / 2) - x 0 1 :=
    (congrArg (fun y : X => y 0) (hs.init (x 0))).trans launch₀
  have w₁ : w 0 1 = x 0 0 - x 0 1 / 2 :=
    (congrArg (fun y : X => y 1) (hs.init (x 0))).trans launch₁
  rw [he]
  simp only [F, CircleCascade.axial, w₀, w₁]
  ring

end
```
