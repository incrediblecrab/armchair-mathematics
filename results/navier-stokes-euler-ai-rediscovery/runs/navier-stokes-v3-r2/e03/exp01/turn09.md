```lean
open Filter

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
    hC.contDiffAt.isSymmSndFDerivAt (by simp [minSmoothness] <;> infer_instance)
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

private theorem loop_param_deriv {F D : ℝ → ℝ → ℝ} {a s b : ℝ}
    (hs : s ∈ Ioo a b)
    (hF : ∀ z ∈ Ioo a b, ContinuousOn (F z) (Icc 0 1))
    (hD : ContinuousOn (fun q : ℝ × ℝ => D q.1 q.2) (Icc a b ×ˢ Icc 0 1))
    (hd : ∀ z ∈ Ioo a b, ∀ u ∈ Icc 0 1, HasDerivAt (fun w => F w u) (D z u) z) :
    HasDerivAt (fun z => ∫ u in (0:ℝ)..1, F z u) (∫ u in (0:ℝ)..1, D s u) s := by
  let μ : Measure ℝ := volume.restrict (Ioc (0:ℝ) 1)
  have intSlice {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) : Integrable g μ := by
    have hg' : ContinuousOn g (uIcc 0 1) := by rwa [uIcc_of_le zero_le_one]
    exact (hg'.intervalIntegrable (μ := volume)).1
  have hn := Ioo_mem_nhds hs.1 hs.2
  have hθ : ∀ᵐ u ∂μ, u ∈ Ioc (0:ℝ) 1 := ae_restrict_mem measurableSet_Ioc
  have hm : ∀ᶠ z in nhds s, AEStronglyMeasurable (F z) μ := by
    filter_upwards [hn] with z hz
    exact (intSlice (hF z hz)).aestronglyMeasurable
  have hDs : ContinuousOn (D s) (Icc 0 1) := by
    have hmap : Continuous (fun u : ℝ => (s, u)) := by fun_prop
    exact hD.comp hmap.continuousOn (fun u hu => ⟨⟨hs.1.le, hs.2.le⟩, hu⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hD.norm
  have hbound : ∀ᵐ u ∂μ, ∀ z ∈ Ioo a b, ‖D z u‖ ≤ M := by
    filter_upwards [hθ] with u hu
    intro z hz
    exact hM ⟨(z, u), ⟨⟨hz.1.le, hz.2.le⟩, ⟨hu.1.le, hu.2⟩⟩, rfl⟩
  have hdiff : ∀ᵐ u ∂μ, ∀ z ∈ Ioo a b, HasDerivAt (fun w => F w u) (D z u) z := by
    filter_upwards [hθ] with u hu
    exact fun z hz => hd z hz u ⟨hu.1.le, hu.2⟩
  have hMi : Integrable (fun _ : ℝ => M) μ := intSlice continuousOn_const
  have hh := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hn hm
    (intSlice (hF s hs)) (intSlice hDs).aestronglyMeasurable hbound hMi hdiff).2
  simpa only [intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1), μ] using hh

private noncomputable def materialCirc (C : LoopPar → V) (s : ℝ) :=
  ∫ u in (0:ℝ)..1, inner ℝ (loopD C timeDir (s,u)) (loopD C labelDir (s,u))

private theorem circulation_accel {C : LoopPar → V} (hC : ContDiff ℝ ∞ C)
    (hclosed : ∀ t : ℝ, C (t,1) = C (t,0)) (s : ℝ) :
    HasDerivAt (materialCirc C)
      (∫ u in (0:ℝ)..1, inner ℝ (loopD (loopD C timeDir) timeDir (s,u))
        (loopD C labelDir (s,u))) s := by
  let W := loopD C timeDir
  let Q := loopD C labelDir
  let A := loopD W timeDir
  let Z := loopD Q timeDir
  have hw : ContDiff ℝ ∞ W := loopD_smooth hC _
  have hq : ContDiff ℝ ∞ Q := loopD_smooth hC _
  have ha : Continuous A := (loopD_smooth hw _).continuous
  have hz : Continuous Z := (loopD_smooth hq _).continuous
  have hwc := hw.continuous
  have hqc := hq.continuous
  let F (z : LoopPar) := inner ℝ (W z) (Q z)
  let J (z : LoopPar) := inner ℝ (W z) (Z z)
  let N (z : LoopPar) := inner ℝ (A z) (Q z)
  have hf : Continuous F := by dsimp [F]; fun_prop
  have hj : Continuous J := by dsimp [J]; fun_prop
  have hn : Continuous N := by dsimp [N]; fun_prop
  have slice (t : ℝ) : Continuous (fun u : ℝ => (t,u)) := continuous_const.prodMk continuous_id
  have hg : HasDerivAt (materialCirc C)
      (∫ u in (0:ℝ)..1, J (s,u) + N (s,u)) s := by
    apply loop_param_deriv (F := fun t u => F (t,u)) (D := fun t u => J (t,u) + N (t,u))
      (a := s-1) (b := s+1) (show s ∈ Ioo (s-1) (s+1) from ⟨by linarith, by linarith⟩)
    · exact fun t _ => (hf.comp (slice t)).continuousOn
    · exact (hj.add hn).continuousOn
    · exact fun t _ u _ => (loop_time hw t u).inner ℝ (loop_time hq t u)
  have hzero : (∫ u in (0:ℝ)..1, J (s,u)) = 0 := closed_loop_kinetic hC hclosed s
  have hji : IntervalIntegrable (fun u : ℝ => J (s,u)) volume 0 1 :=
    (hj.comp (slice s)).intervalIntegrable ..
  have hni : IntervalIntegrable (fun u : ℝ => N (s,u)) volume 0 1 :=
    (hn.comp (slice s)).intervalIntegrable ..
  rw [intervalIntegral.integral_add hji hni, hzero, zero_add] at hg
  exact hg

private theorem material_velocity_deriv {v : V → ℝ → V} {q : ℝ → V} {s : ℝ}
    (hv : DifferentiableAt ℝ (↿v) (q s, s))
    (hq : HasDerivAt q (v (q s) s) s) :
    HasDerivAt (fun t => v (q t) t)
      (deriv (v (q s) ·) s + fderiv ℝ (v · s) (q s) (v (q s) s)) s := by
  let L := fderiv ℝ (↿v) (q s, s)
  have hL : HasFDerivAt (fun z : V × ℝ => v z.1 z.2) L (q s, s) := hv.hasFDerivAt
  have ht : HasDerivAt (v (q s) ·) (L (0, 1)) s :=
    HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q s,t)) s hL
      ((hasDerivAt_const s (q s)).prodMk (hasDerivAt_id s))
  let I := (ContinuousLinearMap.id ℝ V).prod (0 : V →L[ℝ] ℝ)
  have hi : HasFDerivAt (fun x : V => (x, s)) I (q s) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const ..)
  have hx : HasFDerivAt ((fun z : V × ℝ => v z.1 z.2) ∘ (fun x : V => (x,s)))
      (L.comp I) (q s) := hL.comp (q s) hi
  change HasFDerivAt (v · s) (L.comp I) (q s) at hx
  have hpath := HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => (q t,t)) s hL
    (hq.prodMk (hasDerivAt_id s))
  change HasDerivAt (fun t => v (q t) t) (L (v (q s) s, 1)) s at hpath
  rw [ht.deriv, hx.fderiv]
  change HasDerivAt (fun t => v (q t) t) (L (0, 1) + L (v (q s) s, 0)) s
  rw [← map_add, show ((0, 1) : V × ℝ) + (v (q s) s, 0) = (v (q s) s, 1) by simp]
  exact hpath

private theorem gradient_loop_integral {q Q : ℝ → V} {p : V → ℝ}
    (hq : ContDiff ℝ ∞ q) (hQ : ∀ u, HasDerivAt q (Q u) u)
    (hp : ContDiff ℝ ∞ p) (hcut : q 1 = q 0) :
    IntervalIntegrable (fun u => inner ℝ (gradient p (q u)) (Q u)) volume 0 1 ∧
    (∫ u in (0:ℝ)..1, inner ℝ (gradient p (q u)) (Q u)) = 0 := by
  let F := fun u => p (q u)
  let D := fun u => inner ℝ (gradient p (q u)) (Q u)
  have hd (u : ℝ) : HasDerivAt F (D u) u :=
    (hp.differentiable (by simp) _).hasGradientAt.hasFDerivAt.comp_hasDerivAt u (hQ u)
  have hF : ContDiff ℝ ∞ F := hp.comp hq
  have hdf : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hD : Continuous D := by
    rw [show D = deriv F from funext (fun u => (hd u).deriv.symm)]
    exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.comp hdf.continuous
  refine ⟨hD.intervalIntegrable .., ?_⟩
  change (∫ u in (0:ℝ)..1, D u) = 0
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    (hD.intervalIntegrable ..)]
  simp [F, hcut]

private theorem kelvin_local {C : LoopPar → V} {v : V → ℝ → V} {p : V → ℝ} {s : ℝ}
    (hC : ContDiff ℝ ∞ C) (hclosed : ∀ t : ℝ, C (t,1) = C (t,0))
    (hmat : ∀ u : ℝ, (fun t => loopD C timeDir (t,u)) =ᶠ[nhds s] (fun t => v (C (t,u)) t))
    (hv : ∀ u : ℝ, DifferentiableAt ℝ (↿v) (C (s,u),s)) (hp : ContDiff ℝ ∞ p)
    (heq : ∀ u : ℝ, deriv (v (C (s,u)) ·) s + fderiv ℝ (v · s) (C (s,u)) (v (C (s,u)) s) =
      Δ (v · s) (C (s,u)) - gradient p (C (s,u))) :
    HasDerivAt (materialCirc C)
      (∫ u in (0:ℝ)..1, inner ℝ (Δ (v · s) (C (s,u))) (loopD C labelDir (s,u))) s := by
  let A := loopD (loopD C timeDir) timeDir
  let Q := loopD C labelDir
  have hacc (u : ℝ) : A (s,u) = Δ (v · s) (C (s,u)) - gradient p (C (s,u)) := by
    have hq : HasDerivAt (fun t => C (t,u)) (v (C (s,u)) s) s := by
      rw [← (hmat u).eq_of_nhds]
      exact loop_time hC s u
    have hd := material_velocity_deriv (q := fun t => C (t,u)) (hv u) hq
    exact ((loop_time (loopD_smooth hC timeDir) s u).deriv.symm.trans
      (hmat u).deriv_eq).trans (hd.deriv.trans (heq u))
  have hsmooth : ContDiff ℝ ∞ (fun u : ℝ => C (s,u)) :=
    hC.comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨hpi, hpz⟩ := gradient_loop_integral hsmooth (loop_label hC s) hp (hclosed s)
  change IntervalIntegrable (fun u => inner ℝ (gradient p (C (s,u))) (Q (s,u))) volume 0 1 at hpi
  change (∫ u in (0:ℝ)..1, inner ℝ (gradient p (C (s,u))) (Q (s,u))) = 0 at hpz
  have hins : Continuous (fun u : ℝ => (s,u)) := continuous_const.prodMk continuous_id
  have ha : Continuous A := (loopD_smooth (loopD_smooth hC timeDir) timeDir).continuous
  have hq : Continuous Q := (loopD_smooth hC labelDir).continuous
  have hi : Continuous (fun z : LoopPar => inner ℝ (A z) (Q z)) := by fun_prop
  have hai : IntervalIntegrable (fun u => inner ℝ (A (s,u)) (Q (s,u))) volume 0 1 :=
    (hi.comp hins).intervalIntegrable ..
  have hid : (∫ u in (0:ℝ)..1, inner ℝ (Δ (v · s) (C (s,u))) (Q (s,u))) =
      ∫ u in (0:ℝ)..1, inner ℝ (A (s,u)) (Q (s,u)) := calc
    _ = ∫ u in (0:ℝ)..1, inner ℝ (A (s,u)) (Q (s,u)) +
          inner ℝ (gradient p (C (s,u))) (Q (s,u)) := by
      apply intervalIntegral.integral_congr
      intro u _
      change inner ℝ (Δ (v · s) (C (s,u))) (Q (s,u)) =
        inner ℝ (A (s,u)) (Q (s,u)) + inner ℝ (gradient p (C (s,u))) (Q (s,u))
      rw [← (eq_sub_iff_add_eq.mp (hacc u)), inner_add_left]
    _ = _ := by rw [intervalIntegral.integral_add hai hpi, hpz, add_zero]
  change HasDerivAt _ (∫ u in (0:ℝ)..1, inner ℝ (Δ (v · s) (C (s,u))) (Q (s,u))) s
  rw [hid]
  exact circulation_accel hC hclosed s

private theorem kelvin_solution {u₀ : V → V} {v : V → ℝ → V} {p : V → ℝ → ℝ}
    {C : LoopPar → V} {s : ℝ}
    (hsol : NSGlobalSol 1 u₀ (fun _ _ => 0) v p) (hs : 0 < s)
    (hC : ContDiff ℝ ∞ C) (hclosed : ∀ t : ℝ, C (t,1) = C (t,0))
    (hmat : ∀ u : ℝ, (fun t => loopD C timeDir (t,u)) =ᶠ[nhds s] (fun t => v (C (t,u)) t)) :
    HasDerivAt (materialCirc C)
      (∫ u in (0:ℝ)..1, inner ℝ (Δ (v · s) (C (s,u))) (loopD C labelDir (s,u))) s := by
  have hn (x : V) : univ ×ˢ Ici (0:ℝ) ∈ nhds (x,s) :=
    prod_mem_nhds Filter.univ_mem (Ici_mem_nhds hs)
  have hi : ContDiff ℝ ∞ (fun x : V => (x,s)) := contDiff_id.prodMk contDiff_const
  have hm : MapsTo (fun x : V => (x,s)) univ (univ ×ˢ Ici (0:ℝ)) :=
    fun x _ => ⟨mem_univ x, hs.le⟩
  have hpc : ContDiffOn ℝ ∞ ((↿p) ∘ (fun x : V => (x,s))) univ :=
    hsol.pressure_smooth.comp hi.contDiffOn hm
  apply kelvin_local (v := v) (p := p · s) hC hclosed hmat
    (fun u => (hsol.velocity_smooth.contDiffAt (hn (C (s,u)))).differentiableAt (by simp))
    (contDiffOn_univ.mp hpc)
  intro u
  have eqn := hsol.equation (C (s,u)) s hs.le
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)] at eqn
  simpa using eqn
```
