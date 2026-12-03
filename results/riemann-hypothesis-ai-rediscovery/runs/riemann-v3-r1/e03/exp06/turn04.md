```lean
open Complex Real MeasureTheory Metric Set
open scoped Topology ComplexConjugate

theorem shiftedLi_positive_moment {R : ℝ} {u : ℂ → ℝ} {v : ℂ → ℂ}
    (hu : ∀ z ∈ sphere (0 : ℂ) |R|, 0 ≤ u z)
    (hv : ∀ z ∈ sphere (0 : ℂ) |R|, ‖v z‖ = 1) :
    ‖circleAverage (fun z => v z * (u z : ℂ)) 0 R‖ ≤ circleAverage u 0 R := by
  refine Real.norm_circleAverage_le_circleAverage_norm.trans
    (le_of_eq (Real.circleAverage_congr_sphere ?_))
  intro z hz
  simp [hv z hz, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hu z hz)]

private theorem shiftedLi_mean {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R)) : circleAverage g 0 R = g 0 := by
  apply DiffContOnCl.circleAverage
  rwa [abs_of_pos hR]

theorem shiftedLi_caratheodory_moment {R : ℝ} (hR : 0 < R) {g p : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R)) (hp : DiffContOnCl ℂ p (ball 0 R))
    (hreal : ∀ z ∈ sphere (0 : ℂ) R, 0 ≤ (g z).re)
    (hp0 : p 0 = 0) (hphase : ∀ z ∈ sphere (0 : ℂ) R, ‖p z‖ = 1) :
    ‖circleAverage (fun z => conj (p z) * g z) 0 R‖ ≤ 2 * (g 0).re := by
  have hs : sphere (0 : ℂ) R ⊆ closure (ball 0 R) := by
    rw [closure_ball _ hR.ne']
    exact sphere_subset_closedBall
  have Cg := hg.continuousOn.mono hs
  have Cp := hp.continuousOn.mono hs
  let F : ℂ → ℂ := fun z => conj (p z) * g z
  let H : ℂ → ℂ := fun z => conj (p z * g z)
  have Fi : CircleIntegrable F 0 R :=
    ContinuousOn.circleIntegrable hR.le
      ((Complex.continuous_conj.comp_continuousOn Cp).mul Cg)
  have Hi : CircleIntegrable H 0 R :=
    ContinuousOn.circleIntegrable hR.le
      (Complex.continuous_conj.comp_continuousOn (Cp.mul Cg))
  have hpg : DiffContOnCl ℂ (fun z => p z * g z) (ball 0 R) :=
    ⟨hp.differentiableOn.mul hg.differentiableOn, hp.continuousOn.mul hg.continuousOn⟩
  have hH : circleAverage H 0 R = 0 := calc
    _ = conj (circleAverage (fun z => p z * g z) 0 R) :=
      Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm
        (ContinuousOn.circleIntegrable hR.le (Cp.mul Cg))
    _ = 0 := by simp [shiftedLi_mean hR hpg, hp0]
  have hsum : F + H = fun z => conj (p z) * ((2 * (g z).re : ℝ) : ℂ) := by
    funext z
    change conj (p z) * g z + conj (p z * g z) = _
    rw [map_mul, ← mul_add, Complex.add_conj]
  have havg : circleAverage (fun z => (g z).re) 0 R = (g 0).re := calc
    _ = (circleAverage g 0 R).re :=
      Complex.reCLM.circleAverage_comp_comm (ContinuousOn.circleIntegrable hR.le Cg)
    _ = _ := by rw [shiftedLi_mean hR hg]
  change ‖circleAverage F 0 R‖ ≤ _
  calc
    _ = ‖circleAverage (fun z => conj (p z) * ((2 * (g z).re : ℝ) : ℂ)) 0 R‖ := by
      rw [← hsum, Real.circleAverage_add Fi Hi, hH, add_zero]
    _ ≤ circleAverage (fun z => 2 * (g z).re) 0 R :=
      shiftedLi_positive_moment
        (by rw [abs_of_pos hR]; intro z hz; exact mul_nonneg (by norm_num) (hreal z hz))
        (by rw [abs_of_pos hR]; intro z hz; simpa using hphase z hz)
    _ = 2 * (g 0).re := by
      change circleAverage ((2 : ℝ) • (fun z => (g z).re)) 0 R = _
      rw [Real.circleAverage_smul, havg, smul_eq_mul]

theorem shiftedLi_cauchy_moment (g : ℂ → ℂ) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    (cauchyPowerSeries g 0 R n) (fun _ => (R : ℂ)) =
      circleAverage (fun z => ((R : ℂ) / z) ^ n * g z) 0 R := by
  rw [cauchyPowerSeries_apply, Real.circleAverage_eq_circleIntegral hR.ne']
  simp only [sub_zero, smul_eq_mul, mul_left_comm, mul_assoc, mul_comm]

#check iteratedDeriv_succ'
#check Complex.mul_conj
#check Complex.normSq_eq_norm_sq
#check Convex.is_const_of_fderivWithin_eq_zero
#check DifferentiableOn.deriv
#check DifferentiableOn.diffContOnCl
#check DiffContOnCl.hasFPowerSeriesOnBall
#check FormalMultilinearSeries.coeff
#check HasFPowerSeriesAt.factorial_smul
```
