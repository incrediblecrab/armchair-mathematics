```lean
open CircleCascade in
/-- A compactly supported admissible datum with a translating core. For
`2*r < 1`, the particles initially at `0` and at the first unit vector have
initial logarithmic separation rate `-a` and zero relative transverse speed,
although the spatial velocity derivative vanishes near both particles. -/
theorem translating_core_datum (a r : ℝ) (hr : 0 < r) :
    ∃ u : X → X, AdmissibleInit u ∧
      (∀ x, ‖x‖ < r → u x = a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∧
      (∀ x, 2 * r < ‖x‖ → u x = 0) := by
  classical
  let χ : ContDiffBump (0 : X) := ⟨r, 2 * r, hr, by linarith⟩
  let e (i : Fin 3) : X := EuclideanSpace.single i (1 : ℝ)
  let pr : X →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  let ψ : X → ℝ := fun z => χ z * (a * pr z)
  let J := fderiv ℝ ψ
  let L (i : Fin 3) : (X →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (e i)
  let V : X → X := fun z => J z (e 1) • e 0 - J z (e 0) • e 1
  have csψ : ContDiff ℝ ∞ ψ := χ.contDiff.mul (contDiff_const.mul pr.contDiff)
  have csJ : ContDiff ℝ ∞ J := by
    dsimp only [J]
    first | exact csψ.fderiv_right (by simp) | fun_prop (disch := simp)
  have csP (i : Fin 3) : ContDiff ℝ ∞ (fun z => J z (e i)) :=
    (L i).contDiff.comp csJ
  have csV : ContDiff ℝ ∞ V :=
    ((csP 1).smul contDiff_const).sub ((csP 0).smul contDiff_const)
  have compactFrom {E F : Type} [Zero E] [Zero F] {f : X → E} {g : X → F}
      (hf : HasCompactSupport f) (hz : ∀ z, f z = 0 → g z = 0) :
      HasCompactSupport g := by
    apply IsCompact.of_isClosed_subset hf (isClosed_tsupport _)
    apply closure_mono
    exact fun z hgz hfz => hgz (hz z hfz)
  have cpψ : HasCompactSupport ψ := compactFrom χ.hasCompactSupport
    (fun z hz => by simp [ψ, hz])
  have cpJ : HasCompactSupport J := by
    dsimp only [J]
    first
    | apply cpψ.fderiv
    | apply IsCompact.of_isClosed_subset cpψ (isClosed_tsupport _)
      exact tsupport_fderiv_subset ..
  have cpV : HasCompactSupport V :=
    compactFrom cpJ (fun z hz => by simp [V, hz])
  have hdiv (x : X) : divR V x = 0 := by
    let M (i : Fin 3) := (L i).comp (fderiv ℝ J x)
    have hP (i : Fin 3) : HasFDerivAt (fun z => J z (e i)) (M i) x :=
      (L i).hasFDerivAt.comp x ((csJ.differentiable (by simp) x).hasFDerivAt)
    have hV : HasFDerivAt V ((M 1).smulRight (e 0) - (M 0).smulRight (e 1)) x :=
      ((hP 1).smul_const (e 0)).sub ((hP 0).smul_const (e 1))
    have tr (d : X →L[ℝ] ℝ) (w : X) :
        LinearMap.trace ℝ X (d.toLinearMap.smulRight w) = d w := by
      first | apply LinearMap.trace_smulRight | exact?
    have hs : IsSymmSndFDerivAt ℝ ψ x := by
      first
      | exact csψ.contDiffAt.isSymmSndFDerivAt (by simp)
      | apply csψ.isSymmSndFDerivAt <;> simp
    rw [divR, hV.fderiv]
    change LinearMap.trace ℝ X
      ((M 1).toLinearMap.smulRight (e 0) - (M 0).toLinearMap.smulRight (e 1)) = 0
    rw [map_sub, tr, tr]
    exact sub_eq_zero.mpr (hs (e 0) (e 1))
  have hdec (m : ℕ) (K : ℝ) : ∃ C : ℝ, ∀ x,
      ‖iteratedFDeriv ℝ m V x‖ ≤ C / (1 + ‖x‖) ^ K := by
    have cm : IsCompact (tsupport (iteratedFDeriv ℝ m V)) := by
      first
      | apply cpV.iteratedFDeriv
      | apply IsCompact.of_isClosed_subset cpV (isClosed_tsupport _)
        exact tsupport_iteratedFDeriv_subset ..
    have hc := ContDiff.continuous_iteratedFDeriv
      (show (m : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top) csV
    have cw : Continuous (fun x : X => (1 + ‖x‖) ^ K) := by
      apply Continuous.rpow_const (continuous_const.add continuous_norm)
      intro x
      first | left; positivity | positivity
    obtain ⟨C, hC⟩ := cm.bddAbove_image (hc.norm.mul cw).continuousOn
    refine ⟨max C 0, fun x => (le_div_iff₀ (Real.rpow_pos_of_pos (by positivity) K)).mpr ?_⟩
    by_cases hx : x ∈ tsupport (iteratedFDeriv ℝ m V)
    · exact (hC (mem_image_of_mem _ hx)).trans (le_max_left _ _)
    · have hz : iteratedFDeriv ℝ m V x = 0 := by
        by_contra hn
        exact hx (subset_closure (show x ∈ Function.support (iteratedFDeriv ℝ m V) from hn))
      simpa only [hz, norm_zero, zero_mul] using (le_max_right C 0)
  refine ⟨V, ⟨csV, hdiv, hdec⟩, ?_, ?_⟩
  · intro x hx
    have ho : IsOpen {z : X | ‖z‖ < r} := isOpen_lt continuous_norm continuous_const
    have he : ψ =ᶠ[nhds x] (fun z => a * pr z) := by
      filter_upwards [ho.mem_nhds hx] with z hz
      have hzr : ‖z‖ < r := hz
      have hb : z ∈ Metric.closedBall (0 : X) χ.rIn := by
        change dist z 0 ≤ r
        simpa only [dist_zero_right] using hzr.le
      simp [ψ, χ.one_of_mem_closedBall hb]
    have hd : HasFDerivAt (fun z => a * pr z) (a • pr) x := pr.hasFDerivAt.const_smul a
    have hj : J x = a • pr := (hd.congr_of_eventuallyEq he).fderiv
    first
    | simpa [V, hj, e, pr]
    | simp [V, hj, e, pr, EuclideanSpace.single_apply]
  · intro x hx
    have ho : IsOpen {z : X | 2 * r < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have he : ψ =ᶠ[nhds x] (fun _ => (0 : ℝ)) := by
      filter_upwards [ho.mem_nhds hx] with z hz
      have hzr : 2 * r < ‖z‖ := hz
      have hb : χ z = 0 := by
        by_contra hn
        have hm : z ∈ Function.support (fun y : X => χ y) := hn
        rw [χ.support_eq] at hm
        have hh := Metric.mem_ball.mp hm
        change dist z 0 < 2 * r at hh
        rw [dist_zero_right] at hh
        exact (not_lt_of_ge hzr.le) hh
      simp [ψ, hb]
    have hj : J x = 0 := ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq he).fderiv
    simp [V, hj]
```
