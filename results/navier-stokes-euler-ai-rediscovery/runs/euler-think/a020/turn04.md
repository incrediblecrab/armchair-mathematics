```lean
open CircleCascade in
theorem material_pressure_primitive_on
    {v : X → ℝ → X} {p : X → ℝ → ℝ} {I : Set ℝ} (hI : IsOpen I)
    (hv : ContDiffOn ℝ ∞ (↿v) (univ ×ˢ I))
    (he : ∀ y t, t ∈ I →
      deriv (v y ·) t + fderiv ℝ (v · t) y (v y t) = -gradient (p · t) y)
    {x : ℝ → X} {a b : ℝ} (hJ : uIcc a b ⊆ I)
    (hx : ∀ t ∈ uIcc a b, HasDerivAt x (v (x t) t) t) (w : X) :
    let G := fun t => fderiv ℝ (v · t) (x t)
    (∫ t in a..b, fderiv ℝ (gradient (p · t)) (x t) w) =
      G a w - G b w - ∫ t in a..b, G t (G t w) := by
  let G := fun t => fderiv ℝ (v · t) (x t)
  let V : X × ℝ → X := fun z => v z.1 z.2
  let D := fderiv ℝ V
  let DD := fderiv ℝ D
  let k : ℝ → X × ℝ := fun s => (x s, s)
  let dir : ℝ → X × ℝ := fun s => (v (x s) s, 1)
  let L : X →L[ℝ] (X × ℝ) :=
    (ContinuousLinearMap.id ℝ X).prod (0 : X →L[ℝ] ℝ)
  let B := fun s => DD (k s) (dir s) (L w)
  let C := fun s => D (k s) (L (D (k s) (L w)))
  have smooth {y : X} {s : ℝ} (h : s ∈ I) : ContDiffAt ℝ ∞ V (y, s) := by
    have hn : univ ×ˢ I ∈ nhds (y, s) :=
      prod_mem_nhds (by simp) (hI.mem_nhds h)
    exact (hv (y, s) (mem_of_mem_nhds hn)).contDiffAt hn
  have dV {y : X} {s : ℝ} (h : s ∈ I) : HasFDerivAt V (D (y, s)) (y, s) :=
    ((smooth (y := y) h).differentiableAt (by simp)).hasFDerivAt
  have slice (y : X) (s : ℝ) : HasFDerivAt (fun z : X => (z, s)) L y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const s y)
  have dslice (y : X) {s : ℝ} (h : s ∈ I) :
      HasFDerivAt (v · s) ((D (y, s)).comp L) y := by
    let i : X → X × ℝ := fun z => (z, s)
    have h₁ : HasFDerivAt V (D (y, s)) (i y) := dV h
    have h₂ : HasFDerivAt i L y := slice y s
    exact h₁.comp y h₂
  have hG (s : ℝ) (h : s ∈ I) : G s = (D (k s)).comp L :=
    (dslice (x s) h).fderiv
  have accel (y : X) {s : ℝ} (h : s ∈ I) :
      D (y, s) (v y s, 1) = -gradient (p · s) y := by
    have dt : HasDerivAt (v y ·) (D (y, s) (0, 1)) s :=
      (dV (y := y) h).comp_hasDerivAt s
        ((hasDerivAt_const s y).prodMk (hasDerivAt_id s))
    have eqn := he y s h
    rw [dt.deriv, (dslice y h).fderiv] at eqn
    calc
      D (y, s) (v y s, 1) = D (y, s) (0, 1) + D (y, s) (v y s, 0) := by
        rw [← map_add]
        simp
      _ = _ := eqn
  have path (s : ℝ) (h : s ∈ uIcc a b) : HasDerivAt k (dir s) s :=
    (hx s h).prodMk (hasDerivAt_id s)
  have reg (s : ℝ) (h : s ∈ uIcc a b) : ContDiffAt ℝ 2 D (k s) := by
    have h₃ : ContDiffAt ℝ 3 V (k s) :=
      (smooth (y := x s) (hJ h)).of_le (WithTop.coe_le_coe.mpr le_top)
    exact h₃.fderiv_right le_rfl
  have motion (s : ℝ) (h : s ∈ uIcc a b) :
      HasDerivAt (fun q => G q w) (B s) s := by
    have hd : HasFDerivAt D (DD (k s)) (k s) :=
      ((reg s h).differentiableAt (by simp)).hasFDerivAt
    have along := hd.comp_hasDerivAt s (path s h)
    have evalw : HasDerivAt (fun q => D (k q) (L w)) (B s) s :=
      (ContinuousLinearMap.apply ℝ X (L w)).hasFDerivAt.comp_hasDerivAt s along
    apply evalw.congr_of_eventuallyEq
    filter_upwards [hI.mem_nhds (hJ h)] with q hq
    simp only [hG q hq, ContinuousLinearMap.comp_apply]
  have pressure (s : ℝ) (h : s ∈ uIcc a b) :
      fderiv ℝ (gradient (p · s)) (x s) w = -(C s + B s) := by
    have hd : DifferentiableAt ℝ D (k s) := (reg s h).differentiableAt (by simp)
    have d₀ : HasFDerivAt (fun y : X => D (y, s))
        ((DD (k s)).comp L) (x s) :=
      hd.hasFDerivAt.comp (x s) (slice (x s) s)
    have d₁ : HasFDerivAt (fun y : X => (v y s, (1 : ℝ)))
        (((D (k s)).comp L).prod (0 : X →L[ℝ] ℝ)) (x s) :=
      (dslice (x s) (hJ h)).prodMk (hasFDerivAt_const (1 : ℝ) (x s))
    have gp : gradient (p · s) = fun y => -(D (y, s) (v y s, 1)) := by
      funext y
      rw [accel y (hJ h), neg_neg]
    have dp := (d₀.clm_apply d₁).neg
    change HasFDerivAt (fun y : X => -(D (y, s) (v y s, 1))) _ (x s) at dp
    rw [← gp] at dp
    have symm : IsSymmSndFDerivAt ℝ V (k s) := by
      apply (smooth (y := x s) (hJ h)).isSymmSndFDerivAt <;> simp
    rw [dp.fderiv]
    change -(C s + DD (k s) (L w) (dir s)) = -(C s + DD (k s) (dir s) (L w))
    rw [show DD (k s) (L w) (dir s) = DD (k s) (dir s) (L w) from symm _ _]
  have cD : ContinuousOn (fun s => D (k s)) (uIcc a b) :=
    fun s h => ((reg s h).continuousAt.comp (path s h).continuousAt).continuousWithinAt
  have cDD : ContinuousOn (fun s => DD (k s)) (uIcc a b) := by
    intro s h
    have hc : ContDiffAt ℝ 1 DD (k s) := (reg s h).fderiv_right le_rfl
    exact (hc.continuousAt.comp (path s h).continuousAt).continuousWithinAt
  have cv : ContinuousOn (fun s => V (k s)) (uIcc a b) :=
    fun s h => ((smooth (y := x s) (hJ h)).continuousAt.comp
      (show ContinuousAt k s from (path s h).continuousAt)).continuousWithinAt
  have cd : ContinuousOn dir (uIcc a b) := cv.prodMk continuousOn_const
  have ev {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup F] [NormedSpace ℝ F]
      {A : ℝ → E →L[ℝ] F} {f : ℝ → E}
      (hA : ContinuousOn A (uIcc a b)) (hf : ContinuousOn f (uIcc a b)) :
      ContinuousOn (fun s => A s (f s)) (uIcc a b) := by
    first | exact hA.clm_apply hf | fun_prop
  have cB : ContinuousOn B (uIcc a b) := ev (ev cDD cd) continuousOn_const
  have cDw : ContinuousOn (fun s => D (k s) (L w)) (uIcc a b) :=
    ev cD continuousOn_const
  have cC : ContinuousOn C (uIcc a b) :=
    ev cD (L.continuous.comp_continuousOn cDw)
  have pInt : (∫ s in a..b, fderiv ℝ (gradient (p · s)) (x s) w) =
      ∫ s in a..b, -(C s + B s) :=
    intervalIntegral.integral_congr (fun s h => pressure s h)
  have cInt : (∫ s in a..b, G s (G s w)) = ∫ s in a..b, C s := by
    apply intervalIntegral.integral_congr
    intro s h
    rw [hG s (hJ h)] <;> rfl
  have step : (∫ s in a..b, B s) = G b w - G a w :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt motion cB.intervalIntegrable
  change (∫ s in a..b, fderiv ℝ (gradient (p · s)) (x s) w) =
    G a w - G b w - ∫ s in a..b, G s (G s w)
  rw [pInt, intervalIntegral.integral_neg,
    intervalIntegral.integral_add cC.intervalIntegrable cB.intervalIntegrable, step, cInt]
  abel
```
