```lean
open Complex Real MeasureTheory Metric Set Filter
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

theorem shiftedLi_caratheodory_scaled {R : ℝ} (hR : 0 < R) {g : ℂ → ℂ}
    (hg : DiffContOnCl ℂ g (ball 0 R))
    (hreal : ∀ z ∈ sphere (0 : ℂ) R, 0 ≤ (g z).re) (n : ℕ) :
    ‖(cauchyPowerSeries g 0 R (n + 1)) (fun _ => (R : ℂ))‖ ≤ 2 * (g 0).re := by
  let p : ℂ → ℂ := fun z => (z / (R : ℂ)) ^ (n + 1)
  have hp : Differentiable ℂ p := (differentiable_id.div_const _).pow _
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hn {z : ℂ} (hz : z ∈ sphere (0 : ℂ) R) : ‖z‖ = R := by
    simpa [mem_sphere] using hz
  have hphase : ∀ z ∈ sphere (0 : ℂ) R, ‖p z‖ = 1 := by
    intro z hz
    simp [p, norm_pow, hn hz, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR, hR.ne']
  have h := shiftedLi_caratheodory_moment hR hg hp.differentiableOn.diffContOnCl
    hreal (show p 0 = 0 by simp [p]) hphase
  have hc : (cauchyPowerSeries g 0 R (n + 1)) (fun _ => (R : ℂ)) =
      circleAverage (fun z => ((R : ℂ) / z) ^ (n + 1) * g z) 0 R := by
    rw [cauchyPowerSeries_apply, Real.circleAverage_eq_circleIntegral hR.ne']
    simp only [sub_zero, smul_eq_mul, mul_left_comm, mul_assoc, mul_comm]
  rw [hc]
  refine le_trans (le_of_eq (congrArg norm (Real.circleAverage_congr_sphere ?_))) h
  rw [abs_of_pos hR]
  intro z hz
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp ((hn hz).trans_ne hR.ne')
  have hh : conj z * z = (R : ℂ) ^ 2 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn hz, Complex.ofReal_pow]
  have he : (R : ℂ) / z = conj (z / (R : ℂ)) := by
    rw [map_div₀, Complex.conj_ofReal]
    apply (div_eq_div_iff hz0 hRc).2
    linear_combination -hh
  simp only [p, map_pow, he]

theorem shiftedLi_caratheodory_coeff {r : ℝ} (hr : 0 < r) {g : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt g p 0)
    (hd : DifferentiableOn ℂ g (ball 0 r))
    (hre : ∀ z ∈ ball (0 : ℂ) r, 0 ≤ (g z).re) (n : ℕ) :
    r ^ (n + 1) * ‖p.coeff (n + 1)‖ ≤ 2 * (g 0).re := by
  have hinner : Ioo (0 : ℝ) r ⊆
      {t : ℝ | t ^ (n + 1) * ‖p.coeff (n + 1)‖ ≤ 2 * (g 0).re} := by
    intro t ht
    have hc : closure (ball (0 : ℂ) t) ⊆ ball 0 r := by
      rw [closure_ball _ ht.1.ne']
      exact closedBall_subset_ball ht.2
    have hd' := (hd.mono hc).diffContOnCl
    let T : NNReal := ⟨t, ht.1.le⟩
    have hs := hd'.hasFPowerSeriesOnBall (R := T) (show 0 < T from ht.1)
    have hq : cauchyPowerSeries g 0 t = p :=
      hs.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
    have h := shiftedLi_caratheodory_scaled ht.1 hd'
      (fun z hz => hre z (closedBall_subset_ball ht.2 (sphere_subset_closedBall hz))) n
    rw [hq, FormalMultilinearSeries.apply_eq_pow_smul_coeff, smul_eq_mul, norm_mul, norm_pow] at h
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1] using h
  have hclosed : IsClosed {t : ℝ | t ^ (n + 1) * ‖p.coeff (n + 1)‖ ≤ 2 * (g 0).re} :=
    isClosed_le (by fun_prop) continuous_const
  have hcl : r ∈ closure (Ioo (0 : ℝ) r) := by
    rw [closure_Ioo hr.ne]
    exact ⟨hr.le, le_rfl⟩
  exact closure_minimal hinner hclosed hcl

theorem shiftedLi_disk_log {X : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ X (ball 0 r)) (h0 : X 0 = 1)
    (hn : ∀ z ∈ ball (0 : ℂ) r, X z ≠ 0) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧ ∀ z ∈ ball (0 : ℂ) r,
      HasDerivAt L (deriv X z / X z) z ∧ Complex.exp (L z) = X z := by
  obtain ⟨G, hG⟩ := (convex_ball (0 : ℂ) r).exists_forall_hasDerivWithinAt
    ((hd.deriv isOpen_ball).div hd hn)
  let L : ℂ → ℂ := fun z => G z - G 0
  have hL0 : L 0 = 0 := sub_self _
  have hL (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : HasDerivAt L (deriv X z / X z) z :=
    ((hG z hz).hasDerivAt (isOpen_ball.mem_nhds hz)).sub_const _
  let F : ℂ → ℂ := fun z => X z * Complex.exp (-L z)
  have hF (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : HasDerivAt F 0 z := by
    have hx := ((hd z hz).differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have h : HasDerivAt F (deriv X z * Complex.exp (-L z) +
        X z * (Complex.exp (-L z) * -(deriv X z / X z))) z :=
      hx.mul ((Complex.hasDerivAt_exp _).comp z (hL z hz).neg)
    convert h using 1
    field_simp [hn z hz] <;> ring
  refine ⟨L, hL0, fun z hz => ⟨hL z hz, ?_⟩⟩
  have hconst : F z = F 0 := (convex_ball (0 : ℂ) r).is_const_of_fderivWithin_eq_zero
    (𝕜 := ℂ) (fun w hw => (hF w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      simpa using (hF w hw).hasFDerivAt.hasFDerivWithinAt.fderivWithin
        (isOpen_ball.uniqueDiffOn w hw)) hz (mem_ball_self hr)
  have he : X z / Complex.exp (L z) = 1 := by
    simpa [F, hL0, h0, Complex.exp_neg, div_eq_mul_inv] using hconst
  simpa using ((div_eq_iff (Complex.exp_ne_zero _)).mp he).symm

theorem shiftedLi_zero_of_logCoeff {X : ℂ → ℂ} {r M : ℝ} (hr : 0 < r)
    (hd : DifferentiableOn ℂ X (ball 0 r)) (h0 : X 0 = 1)
    (hb : ∀ z ∈ ball (0 : ℂ) r, ‖X z‖ ≤ M)
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (fun z => (Real.log M : ℂ) - Complex.log (X z)) p 0)
    (n : ℕ) (hbig : 2 * Real.log M < r ^ (n + 1) * ‖p.coeff (n + 1)‖) :
    ∃ z ∈ ball (0 : ℂ) r, X z = 0 := by
  classical
  by_contra! hn
  obtain ⟨L, hL0, hL⟩ := shiftedLi_disk_log hr hd h0 hn
  let g : ℂ → ℂ := fun z => (Real.log M : ℂ) - L z
  have hdg : DifferentiableOn ℂ g (ball 0 r) := by
    intro z hz
    exact ((hasDerivAt_const z (Real.log M : ℂ)).sub
      (hL z hz).1).differentiableAt.differentiableWithinAt
  have him : ContinuousAt (fun z => (L z).im) (0 : ℂ) :=
    Complex.continuous_im.continuousAt.comp (hL 0 (mem_ball_self hr)).1.continuousAt
  have hπ : (L 0).im ∈ Ioo (-Real.pi) Real.pi := by
    rw [hL0]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hnear : ∀ᶠ z in 𝓝 (0 : ℂ), (L z).im ∈ Ioo (-Real.pi) Real.pi :=
    him (isOpen_Ioo.mem_nhds hπ)
  have heq : (fun z => (Real.log M : ℂ) - Complex.log (X z)) =ᶠ[𝓝 (0 : ℂ)] g := by
    filter_upwards [hnear, ball_mem_nhds (0 : ℂ) hr] with z hi hz
    change (Real.log M : ℂ) - Complex.log (X z) = (Real.log M : ℂ) - L z
    rw [← (hL z hz).2, Complex.log_exp hi.1 hi.2.le]
  have hpg : HasFPowerSeriesAt g p 0 := by
    first | exact hp.congr heq | exact hp.congr heq.symm | exact?
  have hre (z : ℂ) (hz : z ∈ ball (0 : ℂ) r) : 0 ≤ (g z).re := by
    have hh : Real.exp (L z).re ≤ M := by
      rw [← Complex.norm_exp, (hL z hz).2]
      exact hb z hz
    simpa [g, sub_nonneg] using Real.log_le_log (Real.exp_pos _) hh
  have h := shiftedLi_caratheodory_coeff hr hpg hdg hre n
  exact (not_lt_of_ge (by simpa [g, hL0] using h)) hbig
```
