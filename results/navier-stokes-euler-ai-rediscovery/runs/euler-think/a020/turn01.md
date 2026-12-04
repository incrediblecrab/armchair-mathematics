```lean
open CircleCascade in
theorem EulerGlobalSol.material_velocity_gradient
    {u₀ : X → X} {v : X → ℝ → X} {p : X → ℝ → ℝ}
    (hs : EulerGlobalSol u₀ v p) {x : ℝ → X} {t : ℝ} (ht : 0 < t)
    (hx : HasDerivAt x (v (x t) t) t) (w : X) :
    HasDerivAt (fun s => fderiv ℝ (v · s) (x s) w)
      (-(fderiv ℝ (gradient (p · t)) (x t) w) -
        fderiv ℝ (v · t) (x t) (fderiv ℝ (v · t) (x t) w)) t := by
  let V : X × ℝ → X := fun z => v z.1 z.2
  let D := fderiv ℝ V
  let Z : X × ℝ := (x t, t)
  let b : X × ℝ := (v (x t) t, 1)
  let L : X →L[ℝ] (X × ℝ) :=
    (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)
  have slice (y : X) (s : ℝ) : HasFDerivAt (fun z : X => (z, s)) L y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have smooth {y : X} {s : ℝ} (h : 0 < s) : ContDiffAt ℝ ∞ V (y, s) := by
    have hn : univ ×ˢ Ici (0 : ℝ) ∈ nhds (y, s) :=
      prod_mem_nhds (by simp) (Ici_mem_nhds h)
    exact (hs.v_smooth (y, s) (mem_of_mem_nhds hn)).contDiffAt hn
  have dV {y : X} {s : ℝ} (h : 0 < s) : HasFDerivAt V (D (y, s)) (y, s) :=
    ((smooth (y := y) h).differentiableAt (by simp)).hasFDerivAt
  have spatial (y : X) {s : ℝ} (h : 0 < s) :
      fderiv ℝ (v · s) y = (D (y, s)).comp L :=
    ((dV (y := y) h).comp y (slice y s)).fderiv
  have accel (y : X) : D (y, t) (v y t, 1) = -gradient (p · t) y := by
    have dt : HasDerivAt (v y ·) (D (y, t) (0, 1)) t :=
      (dV (y := y) ht).comp_hasDerivAt t
        ((hasDerivAt_const t y).prodMk (hasDerivAt_id t))
    have he := hs.equation y t ht.le
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht), dt.deriv, spatial y ht] at he
    calc
      D (y, t) (v y t, 1) = D (y, t) (0, 1) + D (y, t) (v y t, 0) := by
        rw [← map_add]
        simp
      _ = _ := he
  have c₂ : ContDiffAt ℝ 2 V Z :=
    (smooth (y := x t) ht).of_le (by first | exact WithTop.coe_le_coe.mpr le_top | decide)
  have dD : DifferentiableAt ℝ D Z := by
    have c₁ : ContDiffAt ℝ 1 (fderiv ℝ V) Z := by
      first | exact c₂.fderiv_right le_rfl | exact c₂.fderiv_right (by norm_num) | exact?
    exact c₁.differentiableAt (by simp)
  have swap (i j : X × ℝ) : fderiv ℝ D Z i j = fderiv ℝ D Z j i := by
    first
    | exact c₂.isSymmSndFDerivAt le_rfl i j
    | exact c₂.isSymmSndFDerivAt i j
    | have hh : IsSymmSndFDerivAt ℝ V Z := by exact?
      exact hh i j
  have path : HasDerivAt (fun s => (x s, s)) b t :=
    hx.prodMk (hasDerivAt_id t)
  have along : HasDerivAt (fun s => D (x s, s)) (fderiv ℝ D Z b) t :=
    dD.hasFDerivAt.comp_hasDerivAt t path
  have alongw : HasDerivAt (fun s => D (x s, s) (L w))
      (fderiv ℝ D Z b (L w)) t :=
    (ContinuousLinearMap.apply ℝ X (L w)).hasFDerivAt.comp_hasDerivAt t along
  have motion : HasDerivAt (fun s => fderiv ℝ (v · s) (x s) w)
      (fderiv ℝ D Z b (L w)) t := by
    apply alongw.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs'
    simp only [spatial (x s) hs', ContinuousLinearMap.comp_apply]
  have d₀ : HasFDerivAt (fun y : X => D (y, t))
      ((fderiv ℝ D Z).comp L) (x t) :=
    dD.hasFDerivAt.comp (x t) (slice (x t) t)
  have dsp : HasFDerivAt (v · t) ((D Z).comp L) (x t) :=
    (dV (y := x t) ht).comp (x t) (slice (x t) t)
  have d₁ : HasFDerivAt (fun y : X => (v y t, (1 : ℝ)))
      (((D Z).comp L).prod (0 : X →L[ℝ] ℝ)) (x t) :=
    dsp.prodMk (hasFDerivAt_const (1 : ℝ) (x t))
  have da := d₀.clm_apply d₁
  have gp : gradient (p · t) = fun y => -(D (y, t) (v y t, 1)) := by
    funext y
    rw [accel y, neg_neg]
  suffices h : fderiv ℝ D Z b (L w) =
      -(fderiv ℝ (gradient (p · t)) (x t) w) -
        fderiv ℝ (v · t) (x t) (fderiv ℝ (v · t) (x t) w) by
    rwa [← h]
  rw [gp, da.neg.fderiv, spatial (x t) ht, swap b (L w)]
  let A := D Z (L (D Z (L w)))
  let B := fderiv ℝ D Z (L w) b
  first
  | change B = -(-(A + B)) - A
  | change B = -(-(B + A)) - A
  abel
```
