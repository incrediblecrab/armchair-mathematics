import Mathlib

namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory
open scoped Laplacian

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiff ℝ ∞ u₀
  div_free : ∀ x, divR u₀ x = 0
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure AdmissibleForce
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  smooth : ContDiffOn ℝ ∞ (↿f) (Set.univ ×ˢ Set.Ici 0)
  decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ∀ t ≥ 0,
    ‖iteratedFDerivWithin ℝ m (↿f) (Set.univ ×ˢ Set.Ici 0) (x, t)‖ ≤ C / (1 + ‖x‖ + t) ^ K

structure NSGlobalSol (nu : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      nu • Δ (v · t) x - gradient (p · t) x + f x t
  div_free : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  initial_condition : ∀ x, v x 0 = u₀ x
  velocity_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  pressure_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ nu : ℝ, nu > 0 →
    ∀ (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)),
    AdmissibleInit u₀ → AdmissibleForce f → ∃ v p, NSGlobalSol nu u₀ f v p

-- library carried over from navier-stokes-v3-r1

-- from e01/library/l00
namespace Problem

open ContDiff Set InnerProductSpace MeasureTheory

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

theorem force_slice_pointwise {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x t, 0 ≤ t →
      ‖f x t‖ ≤ C / (1 + t)^3 / (1 + ‖x‖)^3 := by
  obtain ⟨C, hC⟩ := hf.decay 0 6
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht
  have h₀ : ‖(↿f) (x,t)‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) := by
    simpa using hC x t ht
  change ‖f x t‖ ≤ C / (1 + ‖x‖ + t) ^ (6 : ℝ) at h₀
  rw [Real.rpow_ofNat] at h₀
  have h₁ : 1 + t ≤ 1 + ‖x‖ + t := by linarith [norm_nonneg x]
  have h₂ : 1 + ‖x‖ ≤ 1 + ‖x‖ + t := by linarith
  have hd : (1 + t)^3 * (1 + ‖x‖)^3 ≤ (1 + ‖x‖ + t)^6 := calc
    _ ≤ (1 + ‖x‖ + t)^3 * (1 + ‖x‖ + t)^3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ 3)
        (pow_le_pow_left₀ (by positivity) h₂ 3) (by positivity) (by positivity)
    _ = _ := by ring
  calc
    ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^6 := h₀
    _ ≤ max C 0 / (1 + ‖x‖ + t)^6 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C 0 / ((1 + t)^3 * (1 + ‖x‖)^3) :=
      div_le_div_of_nonneg_left (le_max_right _ _) (by positivity) hd
    _ = _ := by rw [div_div]

theorem force_slice_continuous {f : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (fun x => f x t) := by
  have hm : MapsTo (fun x : Space3 => (x, t)) univ (univ ×ˢ Ici 0) :=
    fun x _ => ⟨mem_univ x, ht⟩
  exact continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)

private noncomputable def spatialWeight (x : Space3) : ℝ := ((1 + ‖x‖)^3)⁻¹

private theorem spatialWeight_nonneg (x : Space3) : 0 ≤ spatialWeight x := by
  unfold spatialWeight
  positivity

private theorem spatialWeight_memLp : MemLp spatialWeight 2 := by
  have hw : Continuous spatialWeight := by
    have h : Continuous (fun x : Space3 => (1 + ‖x‖)^3) := by fun_prop
    exact h.inv₀ (fun x => by dsimp; positivity)
  apply (memLp_two_iff_integrable_sq_norm hw.aestronglyMeasurable).2
  have hi : Integrable (fun x : Space3 => (1 + ‖x‖) ^ (-(6 : ℝ))) :=
    integrable_one_add_norm (by norm_num [Space3])
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change (1 + ‖x‖) ^ (-(6 : ℝ)) = ‖spatialWeight x‖^2
  rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
    abs_of_nonneg (spatialWeight_nonneg x)]
  unfold spatialWeight
  rw [inv_pow, ← pow_mul]

set_option maxHeartbeats 2000000 in
theorem force_slice_L2_bound {f : Space3 → ℝ → Space3} (hf : AdmissibleForce f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t, 0 ≤ t →
      MemLp (fun x => f x t) 2 ∧
      (eLpNorm (fun x => f x t) 2).toReal ≤ A / (1+t)^3 := by
  obtain ⟨C, hC, hbound⟩ := force_slice_pointwise hf
  let W : ℝ := (eLpNorm spatialWeight 2).toReal
  refine ⟨C * W, mul_nonneg hC ENNReal.toReal_nonneg, ?_⟩
  intro t ht
  let c : ℝ := C / (1+t)^3
  have hc : 0 ≤ c := div_nonneg hC (by positivity)
  have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • spatialWeight) x‖ :=
    Filter.Eventually.of_forall fun x => by
      change ‖f x t‖ ≤ ‖c * spatialWeight x‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hc (spatialWeight_nonneg x))]
      simpa only [c, spatialWeight, div_eq_mul_inv] using hbound x t ht
  have hg : MemLp (c • spatialWeight) 2 volume := spatialWeight_memLp.const_smul c
  have hfmeas := (force_slice_continuous hf ht).aestronglyMeasurable (μ := volume)
  refine ⟨hg.mono hfmeas hmajor, ?_⟩
  calc
    _ ≤ (eLpNorm (c • spatialWeight) 2 volume).toReal :=
      ENNReal.toReal_mono hg.eLpNorm_lt_top.ne (eLpNorm_mono_ae hmajor)
    _ = c * W := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul]
      simp [W, Real.norm_eq_abs, abs_of_nonneg hc]
    _ = _ := by change C / (1+t)^3 * W = C * W / (1+t)^3; ring

theorem scalar_energy_bound {A : ℝ} (hA : 0 ≤ A) {E : ℝ → ℝ}
    (hn : ∀ t ≥ 0, 0 ≤ E t) (hc : ContinuousOn E (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ E t)
    (he : ∀ t > 0, deriv E t ≤ 2 * (A / (1+t)^3) * Real.sqrt (E t)) :
    ∀ t ≥ 0, 1 + E t ≤ (1 + E 0) * Real.exp (A / 2) := by
  let B : ℝ → ℝ := fun t => (A / 2) / (1+t)^2
  let F : ℝ → ℝ := fun t => (1 + E t) * Real.exp (B t)
  have hB (x : ℝ) (hx : 0 ≤ x) : HasDerivAt B (-(A / (1+x)^3)) x := by
    have hp : 0 < 1 + x := by linarith
    have hden := (hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)
    change HasDerivAt (fun s : ℝ => 1 + s) ((0 : ℝ) + 1) x at hden
    rw [zero_add] at hden
    have hq := (hasDerivAt_const x (A / 2)).div (hden.pow 2) (pow_ne_zero 2 hp.ne')
    change HasDerivAt B _ x at hq
    convert hq using 1 <;> first
      | rfl
      | (try norm_num [Pi.pow_apply]) <;> field_simp [hp.ne'] <;> ring
  have hF (x : ℝ) (hx : 0 < x) :
      HasDerivAt F (Real.exp (B x) * (deriv E x - A / (1+x)^3 * (1 + E x))) x := by
    have hu := (hasDerivAt_const x (1 : ℝ)).add (hd x hx).hasDerivAt
    change HasDerivAt (fun s : ℝ => 1 + E s) (0 + deriv E x) x at hu
    rw [zero_add] at hu
    have hprod := hu.mul ((Real.hasDerivAt_exp (B x)).comp x (hB x hx.le))
    change HasDerivAt F _ x at hprod
    convert hprod using 1 <;> first
      | rfl
      | (try dsimp only [Function.comp_apply]) <;> ring
  have hcB : ContinuousOn B (Ici 0) :=
    fun x hx => (hB x hx).continuousAt.continuousWithinAt
  have hcF : ContinuousOn F (Ici 0) :=
    (continuousOn_const.add hc).mul (Real.continuous_exp.comp_continuousOn hcB)
  have hanti : AntitoneOn F (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici _) hcF
    · intro x hx
      rw [interior_Ici] at hx
      exact (hF x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      rw [(hF x hx').deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      apply sub_nonpos.mpr
      have hs : 2 * Real.sqrt (E x) ≤ 1 + E x := by
        nlinarith [Real.sq_sqrt (hn x hx'.le), sq_nonneg (Real.sqrt (E x) - 1)]
      calc
        deriv E x ≤ 2 * (A / (1+x)^3) * Real.sqrt (E x) := he x hx'
        _ = A / (1+x)^3 * (2 * Real.sqrt (E x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hs (by positivity)
  intro t ht
  have hexp : 1 ≤ Real.exp (B t) := calc
    1 = Real.exp 0 := Real.exp_zero.symm
    _ ≤ _ := Real.exp_le_exp.mpr (by dsimp [B]; positivity)
  calc
    1 + E t ≤ F t := by
      simpa only [F, mul_one] using
        mul_le_mul_of_nonneg_left hexp (show 0 ≤ 1 + E t by linarith [hn t ht])
    _ ≤ F 0 := hanti (mem_Ici.mpr (le_refl (0 : ℝ))) (mem_Ici.mpr ht) ht
    _ = _ := by simp [F, B]

noncomputable def kineticEnergy (v : Space3 → ℝ → Space3) (t : ℝ) : ℝ :=
  ∫ x : Space3, ‖v x t‖ ^ 2

theorem bounded_energy_of_energy_inequality {f v : Space3 → ℝ → Space3}
    (hf : AdmissibleForce f)
    (hc : ContinuousOn (kineticEnergy v) (Ici 0))
    (hd : ∀ t > 0, DifferentiableAt ℝ (kineticEnergy v) t)
    (he : ∀ t > 0, deriv (kineticEnergy v) t ≤
      2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (kineticEnergy v t)) :
    ∃ M : ℝ, ∀ t ≥ 0, (∫ x : Space3, ‖v x t‖ ^ 2) < M := by
  obtain ⟨A, hA, hforce⟩ := force_slice_L2_bound hf
  have hn (t : ℝ) (_ht : 0 ≤ t) : 0 ≤ kineticEnergy v t := by
    unfold kineticEnergy
    exact integral_nonneg fun x => sq_nonneg _
  have heA (t : ℝ) (ht : 0 < t) :
      deriv (kineticEnergy v) t ≤ 2 * (A / (1+t)^3) * Real.sqrt (kineticEnergy v t) :=
    (he t ht).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hforce t ht.le).2 (by norm_num)) (Real.sqrt_nonneg _))
  refine ⟨(1 + kineticEnergy v 0) * Real.exp (A / 2), ?_⟩
  intro t ht
  change kineticEnergy v t < _
  linarith only [scalar_energy_bound hA hn hc hd heA t ht]

end Problem

open Set Filter MeasureTheory
open scoped Topology

/-- If a trial loses all its kinetic energy at `T` while its energy times
dissipation tends to `L`, the energy balance determines its collapse rate. -/
theorem necessary_terminal_rate_of_concentrating_energy
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f) {ν T L : ℝ} (hν : 0 < ν) (hT : 0 < T)
    {E D : ℝ → ℝ} (hET : E T = 0)
    (hc : ContinuousWithinAt E (Iic T) T)
    (hn : ∀ t ∈ Ioo 0 T, 0 ≤ E t)
    (hd : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ E t)
    (hED : Tendsto (fun t => E t * D t) (𝓝[<] T) (𝓝 L))
    (hbal : ∀ t ∈ Ioo 0 T,
      |deriv E t + 2 * ν * D t| ≤
        2 * (eLpNorm (fun x => f x t) 2).toReal * Real.sqrt (E t)) :
    Tendsto (fun t => E t ^ 2 / (T - t)) (𝓝[<] T) (𝓝 (4 * ν * L)) := by
  obtain ⟨C, hC⟩ := hf.decay 0 3
  let c : ℝ := max C 0
  have hcn : 0 ≤ c := le_max_right _ _
  let W : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => ((1 + ‖x‖)^3)⁻¹
  have hWn (x) : 0 ≤ W x := by dsimp [W]; positivity
  have hW : MemLp W 2 := by
    have hcont : Continuous W := by
      have h : Continuous (fun x : EuclideanSpace ℝ (Fin 3) => (1 + ‖x‖)^3) := by
        fun_prop
      exact h.inv₀ (fun x => by dsimp; positivity)
    apply (memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable).2
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
        (1 + ‖x‖) ^ (-(6 : ℝ))) := integrable_one_add_norm (by norm_num)
    refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
    change (1 + ‖x‖) ^ (-(6 : ℝ)) = ‖W x‖^2
    rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, Real.norm_eq_abs,
      abs_of_nonneg (hWn x)]
    change ((1 + ‖x‖)^6)⁻¹ = (((1 + ‖x‖)^3)⁻¹)^2
    rw [inv_pow, ← pow_mul]
  let A := (eLpNorm (c • W) 2 volume).toReal
  have hforce (t : ℝ) (ht : 0 ≤ t) : (eLpNorm (fun x => f x t) 2).toReal ≤ A := by
    have hm : MapsTo (fun x : EuclideanSpace ℝ (Fin 3) => (x, t)) univ
        (univ ×ˢ Ici 0) := fun x _ => ⟨mem_univ x, ht⟩
    have hcont : Continuous (fun x => f x t) :=
      continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)
    have hmajor : ∀ᵐ x ∂volume, ‖f x t‖ ≤ ‖(c • W) x‖ :=
      Filter.Eventually.of_forall fun x => by
        have h₀ : ‖(↿f) (x,t)‖ ≤ C / (1 + ‖x‖ + t) ^ (3 : ℝ) := by
          simpa using hC x t ht
        rw [Real.rpow_ofNat] at h₀
        have hp : (1 + ‖x‖)^3 ≤ (1 + ‖x‖ + t)^3 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 3
        change ‖f x t‖ ≤ ‖c * W x‖
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hcn (hWn x))]
        calc
          ‖f x t‖ ≤ C / (1 + ‖x‖ + t)^3 := h₀
          _ ≤ c / (1 + ‖x‖ + t)^3 :=
            div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ c / (1 + ‖x‖)^3 := div_le_div_of_nonneg_left hcn (by positivity) hp
          _ = c * W x := by simp only [W, div_eq_mul_inv]
    have hg : MemLp (c • W) 2 volume := hW.const_smul c
    apply ENNReal.toReal_mono hg.eLpNorm_lt_top.ne
    first
    | exact eLpNorm_mono_ae (hcont.aestronglyMeasurable (μ := volume)) hmajor
    | exact eLpNorm_mono_ae hg.aestronglyMeasurable hmajor
    | exact eLpNorm_mono_ae hmajor

  let B : ℝ → ℝ := fun s =>
    4 * A * E s * Real.sqrt (E s) + 4 * ν * |E s * D s - L|
  have herr (s : ℝ) (hs : s ∈ Ioo 0 T) :
      |2 * E s * deriv E s + 4 * ν * L| ≤ B s := by
    have hw : |deriv E s + 2 * ν * D s| ≤ 2 * A * Real.sqrt (E s) :=
      (hbal s hs).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hforce s hs.1.le) (by norm_num)) (Real.sqrt_nonneg _))
    have h2E : 0 ≤ 2 * E s := mul_nonneg (by norm_num) (hn s hs)
    have h4ν : 0 ≤ 4 * ν := mul_nonneg (by norm_num) hν.le
    calc
      |2 * E s * deriv E s + 4 * ν * L| =
          |2 * E s * (deriv E s + 2 * ν * D s) +
            4 * ν * (L - E s * D s)| := by congr 1 <;> ring
      _ ≤ |2 * E s * (deriv E s + 2 * ν * D s)| +
            |4 * ν * (L - E s * D s)| := abs_add_le _ _
      _ = 2 * E s * |deriv E s + 2 * ν * D s| +
            4 * ν * |E s * D s - L| := by
        rw [abs_mul (2 * E s) _, abs_mul (4 * ν) _, abs_of_nonneg h2E,
          abs_of_nonneg h4ν, abs_sub_comm L (E s * D s)]
      _ ≤ 2 * E s * (2 * A * Real.sqrt (E s)) +
            4 * ν * |E s * D s - L| :=
        add_le_add (mul_le_mul_of_nonneg_left hw h2E) le_rfl
      _ = B s := by dsimp [B]; ring
  have hsub : Iio T ⊆ Iic T := by
    intro x hx
    change x < T at hx
    change x ≤ T
    exact hx.le
  have hE0 : Tendsto E (𝓝[<] T) (𝓝 0) := by
    simpa only [hET] using (hc.mono hsub).tendsto
  have kA : Tendsto (fun _ : ℝ => 4 * A) (𝓝[<] T) (𝓝 (4 * A)) :=
    tendsto_const_nhds
  have kν : Tendsto (fun _ : ℝ => 4 * ν) (𝓝[<] T) (𝓝 (4 * ν)) :=
    tendsto_const_nhds
  have kL : Tendsto (fun _ : ℝ => L) (𝓝[<] T) (𝓝 L) := tendsto_const_nhds
  have hB : Tendsto B (𝓝[<] T) (𝓝 0) := by
    simpa [B, Function.comp_def] using
      (((kA.mul hE0).mul ((Real.continuous_sqrt.tendsto 0).comp hE0)).add
        (kν.mul (hED.sub kL).abs))
  rw [Metric.tendsto_nhdsWithin_nhds] at hB ⊢
  intro ε hε
  obtain ⟨δ, hδ, hnear⟩ := hB ε hε
  refine ⟨min δ T, lt_min hδ hT, ?_⟩
  intro t ht hdist
  have htT : t < T := ht
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htT.le), neg_sub] at hdist
  have ht0 : 0 < t := by linarith [hdist.trans_le (min_le_right δ T)]
  let F : ℝ → ℝ := fun s => E s ^ 2
  have hFc : ContinuousOn F (Icc t T) := by
    intro s hs
    by_cases he : s = T
    · subst s
      exact (hc.pow 2).mono (show Icc t T ⊆ Iic T from fun _ hy => hy.2)
    · exact ((hd s ⟨ht0.trans_le hs.1, lt_of_le_of_ne hs.2 he⟩).continuousAt.pow
        2).continuousWithinAt
  have hFd : DifferentiableOn ℝ F (Ioo t T) := fun s hs =>
    ((hd s ⟨ht0.trans hs.1, hs.2⟩).pow 2).differentiableWithinAt
  obtain ⟨s, hs, hsec⟩ := exists_deriv_eq_slope F htT hFc hFd
  have hs' : s ∈ Ioo 0 T := ⟨ht0.trans hs.1, hs.2⟩
  have hneg : 2 * E s * deriv E s = -(E t ^ 2 / (T - t)) := calc
    _ = deriv F s := by
      have hpow : F = E ^ 2 := by
        funext x
        simp [F, Pi.pow_apply]
      rw [hpow]
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        ((hd s hs').hasDerivAt.pow 2).deriv.symm
    _ = (F T - F t) / (T - t) := hsec
    _ = _ := by simp [F, hET, neg_div]
  have hsd : dist s T < δ := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2.le), neg_sub]
    linarith [hs.1, hdist.trans_le (min_le_left δ T)]
  have hsmall : dist (B s) 0 < ε := by
    first | exact hnear hs.2 hsd | exact hnear s hs.2 hsd
  rw [Real.dist_eq, sub_zero] at hsmall
  rw [Real.dist_eq]
  calc
    |E t ^ 2 / (T - t) - 4 * ν * L| =
        |-(2 * E s * deriv E s + 4 * ν * L)| := by rw [hneg]; congr 1 <;> ring
    _ = |2 * E s * deriv E s + 4 * ν * L| := abs_neg _
    _ ≤ B s := herr s hs'
    _ ≤ |B s| := le_abs_self _
    _ < ε := hsmall



end Problem
