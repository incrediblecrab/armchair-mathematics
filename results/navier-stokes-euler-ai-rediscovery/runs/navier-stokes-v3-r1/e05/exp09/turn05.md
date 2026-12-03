```lean
open MeasureTheory Set
open scoped InnerProductSpace BigOperators Interval

namespace GaussianFlux

abbrev X := EuclideanSpace ℝ (Fin 3)
noncomputable def axis (i : Fin 3) : X := EuclideanSpace.single i 1
noncomputable def weight (ν : ℝ) (y : X) := Real.exp (-‖y‖^2 / (4 * ν))
noncomputable def dens (v : X) := ‖v‖^2 / 2

noncomputable def current (ν : ℝ) (i : Fin 3) (y v u : X) (q : ℝ) :=
  weight ν y * (ν * ⟪v,u⟫_ℝ - (q + dens v) * v i)

noncomputable def currentSlope (ν : ℝ) (i : Fin 3) (y v u w : X) (q qi : ℝ) :=
  weight ν y * (ν * ‖u‖^2 +
    (ν * ⟪v,w⟫_ℝ - (v i + y i / 2) * ⟪v,u⟫_ℝ - qi * v i) -
    (q + dens v) * u i + ((q + dens v) / (2 * ν)) * (y i * v i))

theorem current_hasDerivAt {ν : ℝ} (hν : ν ≠ 0) (i : Fin 3)
    {z V U : ℝ → X} {Q : ℝ → ℝ} {a qi : ℝ} {w : X}
    (hz : HasDerivAt z (axis i) a) (hv : HasDerivAt V (U a) a)
    (hu : HasDerivAt U w a) (hq : HasDerivAt Q qi a) :
    HasDerivAt (fun r => current ν i (z r) (V r) (U r) (Q r))
      (currentSlope ν i (z a) (V a) (U a) w (Q a) qi) a := by
  have he : HasDerivAt (fun r => dens (V r)) ⟪V a,U a⟫_ℝ a := by
    convert (hv.norm_sq.div_const 2) using 1 <;> first | rfl | ring
  have hw : HasDerivAt (fun r => weight ν (z r))
      (weight ν (z a) * (-(z a i / (2*ν)))) a := by
    convert ((hz.norm_sq.neg.div_const (4*ν)).exp) using 1 <;> first
      | rfl
      | (simp [axis, weight, EuclideanSpace.inner_single_right] <;> field_simp [hν] <;> ring)
  have hc : HasDerivAt (fun r => V r i) (U a i) a :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt a hv
  have h := hw.fun_mul (((HasDerivAt.inner ℝ hv hu).const_mul ν).sub
    ((hq.add he).fun_mul hc))
  convert h using 1 <;> first
    | rfl
    | (simp only [currentSlope, Pi.sub_apply, Pi.add_apply, real_inner_self_eq_norm_sq] <;>
        field_simp [hν] <;> ring)

theorem local_balance (ν q : ℝ) (y v vt : X) (u w : Fin 3 → X) (qi : Fin 3 → ℝ)
    (hpde : vt + (1 / 2 : ℝ) • v = ∑ i, (ν • w i -
      (v i + y i / 2) • u i - qi i • axis i))
    (hdiv : ∑ i, u i i = 0) :
    (∑ i, currentSlope ν i y v (u i) (w i) q (qi i)) =
      weight ν y * (⟪v,vt⟫_ℝ + dens v + ν * ∑ i, ‖u i‖^2) +
      weight ν y * ((q + dens v) / (2 * ν)) * ∑ i, y i * v i := by
  have hvel : ⟪v,vt⟫_ℝ + dens v = ∑ i,
      (ν * ⟪v,w i⟫_ℝ - (v i + y i / 2) * ⟪v,u i⟫_ℝ - qi i * v i) := by
    have h := congrArg (fun z : X => ⟪v,z⟫_ℝ) hpde
    simpa [axis, dens, inner_add_right, inner_sub_right, inner_sum, inner_smul_right,
      EuclideanSpace.inner_single_right, real_inner_self_eq_norm_sq, div_eq_mul_inv,
      mul_comm] using h
  unfold currentSlope
  rw [← Finset.mul_sum, hvel]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hdiv]
  ring

#check MeasureTheory.integrable_prod_iff
#check MeasureTheory.measurePreserving_add_right
#check MeasureTheory.Integrable.comp_measurePreserving
#check MeasureTheory.integral_integral_swap
#check MeasureTheory.integral_finsetSum

theorem integral_directional_zero {J S : X → ℝ} (w : X)
    (hJ : Integrable J) (hcS : Continuous S) (hS : Integrable S)
    (hl : ∀ y r, HasDerivAt (fun a : ℝ => J (y + a • w)) (S (y + r • w)) r) :
    (∫ y, S y) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let g : ℝ × X → ℝ := fun z => S (z.2 + z.1 • w)
  have hg : Continuous g := hcS.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hnorm (r : ℝ) : (∫ y, ‖g (r,y)‖) = ∫ y, ‖S y‖ :=
    integral_add_right_eq_self (fun y => ‖S y‖) (r • w)
  have hshift (H : X → ℝ) (hH : Integrable H) (z : X) : Integrable (fun y => H (y+z)) := by
    first
    | exact hH.comp_measurePreserving (measurePreserving_add_right volume z)
    | exact hH.comp_measurePreserving (measurePreserving_add_right (μ := volume) z)
    | exact?
  have hgi : Integrable g (μ.prod volume) := by
    apply (integrable_prod_iff hg.aestronglyMeasurable).2
    refine ⟨Filter.Eventually.of_forall (fun r => hshift S hS (r • w)), ?_⟩
    simp only [hnorm]
    change IntegrableOn (fun _ : ℝ => ∫ y, ‖S y‖) (Ioc 0 1) volume
    exact integrableOn_const (by simp)
  have hFTC (y : X) : (∫ r, g (r,y) ∂μ) = J (y+w) - J y := by
    change (∫ r in Ioc (0:ℝ) 1, S (y+r • w)) = _
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)]
    have hc : Continuous (fun r : ℝ => S (y+r • w)) :=
      hcS.comp (continuous_const.add (continuous_id.smul continuous_const))
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := 1) (fun r _ => hl y r) (hc.intervalIntegrable 0 1)
  have htr (r : ℝ) : (∫ y, g (r,y)) = ∫ y, S y := integral_add_right_eq_self S _
  have heq : (∫ r, (∫ y, g (r,y)) ∂μ) = ∫ y, (∫ r, g (r,y) ∂μ) :=
    integral_integral_swap hgi
  simp only [htr, hFTC] at heq
  rw [integral_sub (hshift J hJ w) hJ, integral_add_right_eq_self, sub_self] at heq
  simpa [μ, Real.volume_Ioc] using heq

end GaussianFlux
```
