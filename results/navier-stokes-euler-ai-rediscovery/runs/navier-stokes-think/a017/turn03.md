```lean
open Set MeasureTheory InnerProductSpace
open scoped RealInnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- Residual circulation on a closed loop is unchanged by pressure. The
bound is uniform in time and scales quadratically under dilation of the loop. -/
set_option maxHeartbeats 2000000 in
theorem admissible_force_residual_circulation_bound
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t →
      ∀ (R : V₃ → V₃) (p : V₃ → ℝ), Continuous R → Differentiable ℝ p →
      (∀ x, R x = f x t - gradient p x) →
      ∀ (a : V₃) (γ u : ℝ → V₃), (∀ s, HasDerivAt γ (u s) s) →
      Continuous u → γ 0 = γ 1 →
      |∫ s in (0 : ℝ)..1, ⟪R (γ s), u s⟫_ℝ| ≤
        C * ∫ s in (0 : ℝ)..1, ‖γ s - a‖ * ‖u s‖ := by
  let S : Set (V₃ × ℝ) := univ ×ˢ Ici 0
  have hconv : Convex ℝ S :=
    (convex_univ : Convex ℝ (univ : Set V₃)).prod (convex_Ici _)
  have huniq : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod (uniqueDiffOn_Ici _)
  have hdiff : DifferentiableOn ℝ (↿f) S := hf.smooth.differentiableOn (by norm_num)
  obtain ⟨D, hD⟩ := hf.decay 1 0
  have hbound (z : V₃ × ℝ) (hz : z ∈ S) :
      ‖fderivWithin ℝ (↿f) S z‖ ≤ max D 0 := by
    rcases z with ⟨x, s⟩
    have h₁ : ‖iteratedFDerivWithin ℝ 1 (↿f) S (x, s)‖ =
        ‖fderivWithin ℝ (↿f) S (x, s)‖ := by
      first
      | apply norm_iteratedFDerivWithin_one <;>
          first | assumption | exact huniq _ hz | exact hdiff _ hz
      | exact?
    rw [← h₁]
    apply le_trans _ (le_max_left D 0)
    simpa only [Real.rpow_zero, div_one] using hD x s hz.2
  refine ⟨max D 0, le_max_right _ _, ?_⟩
  intro t ht R p hR hp hbal a γ u hγ hu hclosed
  have hLip (x : V₃) : ‖f x t - f a t‖ ≤ max D 0 * ‖x - a‖ := by
    have ha : (a, t) ∈ S := ⟨mem_univ _, ht⟩
    have hx : (x, t) ∈ S := ⟨mem_univ _, ht⟩
    have hseg := Convex.norm_image_sub_le_of_norm_fderivWithin_le
      hdiff hbound hconv ha hx
    have hn : ‖((x, t) : V₃ × ℝ) - (a, t)‖ = ‖x - a‖ := by
      change max ‖x - a‖ ‖t - t‖ = ‖x - a‖
      simp
    rw [hn] at hseg
    exact hseg
  have hcγ : Continuous γ :=
    continuous_iff_continuousAt.mpr fun s => (hγ s).continuousAt
  have hfc : Continuous (fun s => f (γ s) t) := by
    have hc : Continuous (fun s => (γ s, t)) := by fun_prop
    have hm : MapsTo (fun s => (γ s, t)) univ S :=
      fun _ _ => ⟨mem_univ _, ht⟩
    have h := hf.smooth.continuousOn.comp hc.continuousOn hm
    exact continuousOn_univ.mp h
  let A : ℝ → ℝ := fun s => ⟪R (γ s), u s⟫_ℝ
  let J : ℝ → ℝ := fun s => ⟪f (γ s) t - f a t, u s⟫_ℝ
  have hA : Continuous A := by dsimp only [A]; fun_prop
  have hJ : Continuous J := by
    have hs : Continuous (fun s => f (γ s) t - f a t) := hfc.sub continuous_const
    first | exact hs.inner hu | dsimp only [J]; fun_prop
  have hInt {g : ℝ → ℝ} (hg : Continuous g) : IntervalIntegrable g volume 0 1 := by
    apply Continuous.intervalIntegrable
    exact hg
  let L : V₃ →L[ℝ] ℝ := (toDual ℝ V₃) (f a t)
  have hgrad (x w : V₃) : ⟪gradient p x, w⟫_ℝ = (fderiv ℝ p x) w := by
    change ((toDual ℝ V₃) ((toDual ℝ V₃).symm (fderiv ℝ p x))) w = _
    simp
  have hder (s : ℝ) :
      HasDerivAt (fun z => p (γ z) - L (γ z)) (J s - A s) s := by
    have hval : J s - A s = (fderiv ℝ p (γ s)) (u s) - L (u s) := by
      change ⟪f (γ s) t - f a t, u s⟫_ℝ - ⟪R (γ s), u s⟫_ℝ =
        (fderiv ℝ p (γ s)) (u s) - ⟪f a t, u s⟫_ℝ
      rw [hbal (γ s)]
      simp only [inner_sub_left, hgrad]
      ring
    rw [hval]
    exact ((hp (γ s)).hasFDerivAt.comp_hasDerivAt s (hγ s)).sub
      (L.hasFDerivAt.comp_hasDerivAt s (hγ s))
  have hperiod : (∫ s in (0 : ℝ)..1, A s) = ∫ s in (0 : ℝ)..1, J s := by
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := (0 : ℝ)) (b := 1) (fun s _ => hder s) (hInt (hJ.sub hA))
    rw [intervalIntegral.integral_sub (hInt hJ) (hInt hA)] at H
    simp only [hclosed, sub_self] at H
    exact (sub_eq_zero.mp H).symm
  change |∫ s in (0 : ℝ)..1, A s| ≤ _
  rw [hperiod]
  calc
    |∫ s in (0 : ℝ)..1, J s| ≤ ∫ s in (0 : ℝ)..1, |J s| := by
      simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioc (0 : ℝ) 1)) (f := J))
    _ ≤ ∫ s in (0 : ℝ)..1, max D 0 * (‖γ s - a‖ * ‖u s‖) := by
      have hM : Continuous (fun s => max D 0 * (‖γ s - a‖ * ‖u s‖)) := by fun_prop
      apply intervalIntegral.integral_mono_on (by norm_num) (hInt hJ.abs) (hInt hM)
      intro s _
      calc
        |J s| ≤ ‖f (γ s) t - f a t‖ * ‖u s‖ := abs_real_inner_le_norm _ _
        _ ≤ (max D 0 * ‖γ s - a‖) * ‖u s‖ :=
          mul_le_mul_of_nonneg_right (hLip (γ s)) (norm_nonneg _)
        _ = _ := mul_assoc _ _ _
    _ = _ := by rw [intervalIntegral.integral_const_mul]
```
