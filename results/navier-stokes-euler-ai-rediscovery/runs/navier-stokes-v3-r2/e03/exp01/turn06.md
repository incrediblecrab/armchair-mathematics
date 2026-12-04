```lean
private abbrev LoopPar := ℝ × ℝ
private abbrev timeDir : LoopPar := (1, 0)
private abbrev labelDir : LoopPar := (0, 1)

private noncomputable def loopD (C : LoopPar → V) (i z : LoopPar) : V :=
  fderiv ℝ C z i

private theorem loopD_smooth {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (i : LoopPar) :
    ContDiff ℝ ∞ (loopD C i) :=
  (ContinuousLinearMap.apply ℝ V i).contDiff.comp (hC.fderiv_right (by simp))

private theorem loop_time {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (s u : ℝ) :
    HasDerivAt (fun t => C (t,u)) (loopD C timeDir (s,u)) s :=
  ((hC.differentiable (by simp) (s,u)).hasFDerivAt).comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s u))

private theorem loop_label {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (s u : ℝ) :
    HasDerivAt (fun w => C (s,w)) (loopD C labelDir (s,u)) u :=
  ((hC.differentiable (by simp) (s,u)).hasFDerivAt).comp_hasDerivAt u
    ((hasDerivAt_const u s).prodMk (hasDerivAt_id u))

private theorem loopD_comm {C : LoopPar → V} (hC : ContDiff ℝ ∞ C) (i j z : LoopPar) :
    loopD (loopD C i) j z = loopD (loopD C j) i z := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ C) := hC.fderiv_right (by simp)
  have he (k : LoopPar) : HasFDerivAt (loopD C k)
      ((ContinuousLinearMap.apply ℝ V k).comp (fderiv ℝ (fderiv ℝ C) z)) z :=
    (ContinuousLinearMap.apply ℝ V k).hasFDerivAt.comp z
      (hd.differentiable (by simp) z).hasFDerivAt
  change fderiv ℝ (loopD C i) z j = fderiv ℝ (loopD C j) z i
  rw [(he i).fderiv, (he j).fderiv]
  have hs : IsSymmSndFDerivAt ℝ C z :=
    hC.contDiffAt.isSymmSndFDerivAt (by
      simp [minSmoothness] <;> first | infer_instance | exact ⟨inferInstance, rfl⟩)
  exact hs j i

private theorem closed_loop_kinetic {C : LoopPar → V} (hC : ContDiff ℝ ∞ C)
    (hclosed : ∀ t : ℝ, C (t,1) = C (t,0)) (s : ℝ) :
    (∫ u in (0:ℝ)..1, inner ℝ (loopD C timeDir (s,u))
      (loopD (loopD C labelDir) timeDir (s,u))) = 0 := by
  let W := fun u : ℝ => loopD C timeDir (s,u)
  let Z := fun u : ℝ => loopD (loopD C timeDir) labelDir (s,u)
  have hw (u : ℝ) : HasDerivAt W (Z u) u := loop_label (loopD_smooth hC _) s u
  have hk (u : ℝ) : HasDerivAt (fun a => inner ℝ (W a) (W a) / 2)
      (inner ℝ (W u) (Z u)) u := by
    convert (((hw u).inner ℝ (hw u)).div_const 2) using 1
    rw [real_inner_comm (W u) (Z u)]
    ring
  have hcut : W 1 = W 0 := by
    have hh := (loop_time hC s 1).deriv
    rw [show (fun t : ℝ => C (t,1)) = (fun t : ℝ => C (t,0)) from funext hclosed,
      (loop_time hC s 0).deriv] at hh
    exact hh.symm
  have hwc : Continuous W := (loopD_smooth hC timeDir).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hzc : Continuous Z := (loopD_smooth (loopD_smooth hC timeDir) labelDir).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hkc : Continuous (fun u => inner ℝ (W u) (Z u)) := by fun_prop
  simp_rw [loopD_comm hC labelDir timeDir]
  change (∫ u in (0:ℝ)..1, inner ℝ (W u) (Z u)) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hk u)
    (hkc.intervalIntegrable ..), hcut, sub_self]

private theorem closed_loop_pressure {C : LoopPar → V} (hC : ContDiff ℝ ∞ C)
    (s : ℝ) (hclosed : C (s,1) = C (s,0)) {p : V → ℝ} (hp : ContDiff ℝ ∞ p) :
    (∫ u in (0:ℝ)..1, inner ℝ (gradient p (C (s,u))) (loopD C labelDir (s,u))) = 0 := by
  let F := fun u : ℝ => p (C (s,u))
  let D := fun u : ℝ => inner ℝ (gradient p (C (s,u))) (loopD C labelDir (s,u))
  have hd (u : ℝ) : HasDerivAt F (D u) u := by
    exact (hp.differentiable (by simp) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt u
      (loop_label hC s u)
  have hF : ContDiff ℝ ∞ F :=
    hp.comp (hC.comp (contDiff_const.prodMk contDiff_id))
  have hD : Continuous D := by
    have he : D = deriv F := funext (fun u => (hd u).deriv.symm)
    rw [he]
    exact (hF.deriv (by simp)).continuous
  change (∫ u in (0:ℝ)..1, D u) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hD.intervalIntegrable ..)]
  simp [F, hclosed]
```
