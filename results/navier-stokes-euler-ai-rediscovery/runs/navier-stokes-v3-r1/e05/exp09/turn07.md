```lean
open MeasureTheory Set Filter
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

set_option maxHeartbeats 800000 in
theorem integral_directional_zero {J S : X → ℝ} (w : X)
    (hJ : Integrable J) (hcS : Continuous S) (hS : Integrable S)
    (hl : ∀ y r, HasDerivAt (fun a : ℝ => J (y + a • w)) (S (y + r • w)) r) :
    (∫ y, S y) = 0 := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  let g : ℝ × X → ℝ := fun z => S (z.2 + z.1 • w)
  have hg : Continuous g := hcS.comp (continuous_snd.add (continuous_fst.smul continuous_const))
  have hnorm (r : ℝ) : (∫ y, ‖g (r,y)‖) = ∫ y, ‖S y‖ :=
    integral_add_right_eq_self (fun y => ‖S y‖) (r • w)
  have hshift (H : X → ℝ) (hH : Integrable H) (z : X) : Integrable (fun y => H (y+z)) :=
    ((measurePreserving_add_right volume z).integrable_comp hH.aestronglyMeasurable).mpr hH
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
  have htr (r : ℝ) : (∫ y, g (r,y)) = ∫ y, S y :=
    integral_add_right_eq_self (μ := volume) S (r • w)
  have heq := integral_integral_swap (μ := μ) (ν := volume) (f := fun r y => g (r,y)) hgi
  simp only [htr, hFTC] at heq
  rw [integral_sub (hshift J hJ w) hJ, integral_add_right_eq_self J w, sub_self] at heq
  change (∫ r in Ioc (0:ℝ) 1, (∫ y, S y)) = 0 at heq
  rw [← intervalIntegral.integral_of_le (zero_le_one : (0:ℝ) ≤ 1)] at heq
  simpa using heq

theorem slice_budget {ν : ℝ} (w : Fin 3 → X) (J S : Fin 3 → X → ℝ)
    (d e diss flux : X → ℝ)
    (hJ : ∀ i, Integrable (J i)) (hcS : ∀ i, Continuous (S i))
    (hS : ∀ i, Integrable (S i))
    (hl : ∀ i y r, HasDerivAt (fun a : ℝ => J i (y + a • w i)) (S i (y + r • w i)) r)
    (hd : Integrable d) (he : Integrable e) (hdis : Integrable diss) (hf : Integrable flux)
    (hbal : ∀ y, ∑ i, S i y = d y + e y + ν * diss y - flux y) :
    (∫ y, d y) = (∫ y, flux y) - ((∫ y, e y) + ν * ∫ y, diss y) := by
  have hz : (∫ y, ∑ i, S i y) = 0 := by
    rw [integral_finsetSum Finset.univ (fun i _ => hS i)]
    exact Finset.sum_eq_zero fun i _ => integral_directional_zero (w i) (hJ i) (hcS i) (hS i) (hl i)
  simp_rw [hbal] at hz
  have hνd : Integrable (fun y => ν * diss y) := hdis.const_mul ν
  have hde : Integrable (fun y => d y + e y) := hd.add he
  have hded : Integrable (fun y => d y + e y + ν * diss y) := hde.add hνd
  rw [integral_sub hded hf, integral_add hde hνd, integral_add hd he, integral_const_mul] at hz
  linarith

noncomputable def energyDensity (ν : ℝ) (v : X → X) (y : X) := weight ν y * dens (v y)
noncomputable def energyRate (ν : ℝ) (v vt : X → X) (y : X) := weight ν y * ⟪v y,vt y⟫_ℝ
noncomputable def dissDensity (ν : ℝ) (u : Fin 3 → X → X) (y : X) :=
  weight ν y * ∑ i, ‖u i y‖^2
noncomputable def fluxDensity (ν : ℝ) (v : X → X) (q : X → ℝ) (y : X) :=
  -(weight ν y * ((q y + dens (v y)) / (2 * ν)) * ∑ i, y i * v y i)
noncomputable def Jfield (ν : ℝ) (v : X → X) (u : Fin 3 → X → X)
    (q : X → ℝ) (i : Fin 3) (y : X) := current ν i y (v y) (u i y) (q y)
noncomputable def Sfield (ν : ℝ) (v : X → X) (u w : Fin 3 → X → X)
    (q : X → ℝ) (qi : Fin 3 → X → ℝ) (i : Fin 3) (y : X) :=
  currentSlope ν i y (v y) (u i y) (w i y) (q y) (qi i y)

set_option maxHeartbeats 1200000 in
theorem gaussian_energy_balance {ν t₀ : ℝ} (hν : ν ≠ 0)
    (V Vt : ℝ → X → X) (u w : Fin 3 → X → X) (q : X → ℝ) (qi : Fin 3 → X → ℝ)
    (hvx : ∀ i y r, HasDerivAt (fun a : ℝ => V t₀ (y+a • axis i)) (u i (y+r • axis i)) r)
    (hux : ∀ i y r, HasDerivAt (fun a : ℝ => u i (y+a • axis i)) (w i (y+r • axis i)) r)
    (hqx : ∀ i y r, HasDerivAt (fun a : ℝ => q (y+a • axis i)) (qi i (y+r • axis i)) r)
    (hpde : ∀ y, Vt t₀ y + (1 / 2 : ℝ) • V t₀ y =
      ∑ i, (ν • w i y - (V t₀ y i + y i / 2) • u i y - qi i y • axis i))
    (hdiv : ∀ y, ∑ i, u i y i = 0)
    (hJ : ∀ i, Integrable (Jfield ν (V t₀) u q i))
    (hcS : ∀ i, Continuous (Sfield ν (V t₀) u w q qi i))
    (hS : ∀ i, Integrable (Sfield ν (V t₀) u w q qi i))
    (he : Integrable (energyDensity ν (V t₀))) (hdis : Integrable (dissDensity ν u))
    (hf : Integrable (fluxDensity ν (V t₀) q))
    {I : Set ℝ} (hI : I ∈ nhds t₀) {G : X → ℝ} (hG : Integrable G)
    (hmeas : ∀ᶠ t in nhds t₀, AEStronglyMeasurable (energyDensity ν (V t)) volume)
    (hdmeas : AEStronglyMeasurable (energyRate ν (V t₀) (Vt t₀)) volume)
    (hbound : ∀ᵐ y ∂volume, ∀ t ∈ I, ‖energyRate ν (V t) (Vt t) y‖ ≤ G y)
    (htime : ∀ y t, t ∈ I → HasDerivAt (fun s => V s y) (Vt t y) t) :
    HasDerivAt (fun t => ∫ y, energyDensity ν (V t) y)
      ((∫ y, fluxDensity ν (V t₀) q y) -
        ((∫ y, energyDensity ν (V t₀) y) + ν * ∫ y, dissDensity ν u y)) t₀ := by
  have hdt (y : X) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => energyDensity ν (V s) y) (energyRate ν (V t) (Vt t) y) t := by
    have hden : HasDerivAt (fun s => dens (V s y)) ⟪V t y,Vt t y⟫_ℝ t := by
      convert ((htime y t ht).norm_sq.div_const 2) using 1 <;> first | rfl | ring
    exact hden.const_mul (weight ν y)
  obtain ⟨hd, hE⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t => energyDensity ν (V t)) (F' := fun t => energyRate ν (V t) (Vt t))
    hI hmeas he hdmeas hbound hG (Filter.Eventually.of_forall hdt)
  have hline (i : Fin 3) (y : X) (r : ℝ) :
      HasDerivAt (fun a : ℝ => Jfield ν (V t₀) u q i (y+a • axis i))
        (Sfield ν (V t₀) u w q qi i (y+r • axis i)) r := by
    have hx : HasDerivAt (fun a : ℝ => y + a • axis i) (axis i) r := by
      simpa using (hasDerivAt_const r y).add ((hasDerivAt_id r).smul_const (axis i))
    exact current_hasDerivAt (z := fun a => y+a • axis i) (V := fun a => V t₀ (y+a • axis i))
      (U := fun a => u i (y+a • axis i)) (Q := fun a => q (y+a • axis i))
      hν i hx (hvx i y r) (hux i y r) (hqx i y r)
  have hbal (y : X) : ∑ i, Sfield ν (V t₀) u w q qi i y =
      energyRate ν (V t₀) (Vt t₀) y + energyDensity ν (V t₀) y +
        ν * dissDensity ν u y - fluxDensity ν (V t₀) q y := by
    calc
      _ = weight ν y * (⟪V t₀ y,Vt t₀ y⟫_ℝ + dens (V t₀ y) + ν * ∑ i, ‖u i y‖^2) +
          weight ν y * ((q y + dens (V t₀ y)) / (2 * ν)) * ∑ i, y i * V t₀ y i :=
        local_balance ν (q y) y (V t₀ y) (Vt t₀ y) (fun i => u i y) (fun i => w i y)
          (fun i => qi i y) (hpde y) (hdiv y)
      _ = _ := by unfold energyRate energyDensity dissDensity fluxDensity; ring
  have hb := slice_budget (ν := ν) axis (Jfield ν (V t₀) u q) (Sfield ν (V t₀) u w q qi)
    (energyRate ν (V t₀) (Vt t₀)) (energyDensity ν (V t₀)) (dissDensity ν u)
    (fluxDensity ν (V t₀) q) hJ hcS hS hline hd he hdis hf hbal
  rw [← hb]
  exact hE

end GaussianFlux
```
