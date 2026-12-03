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

open MeasureTheory Set Filter

namespace PressureFreeTime

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def N (a : X → X) : ℝ := Real.sqrt (∫ x, ‖a x‖ ^ 2)

theorem slice_distance_bound {a b : X → X} {E F : ℝ}
    (ha : Integrable (fun x => ‖a x‖ ^ 2)) (hb : Integrable (fun x => ‖b x‖ ^ 2))
    (hE : (∫ x, ‖a x‖ ^ 2) ≤ E) (hF : (∫ x, ‖b x‖ ^ 2) ≤ F) :
    N (a - b) ≤ Real.sqrt (2 * (E + F)) := by
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∫ x, 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
        ((ha.add hb).const_mul 2)
      apply Eventually.of_forall
      intro x
      change ‖a x - b x‖ ^ 2 ≤ 2 * (‖a x‖ ^ 2 + ‖b x‖ ^ 2)
      calc
        ‖a x - b x‖ ^ 2 ≤ (‖a x‖ + ‖b x‖)^2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ ≤ _ := by nlinarith [sq_nonneg (‖a x‖ - ‖b x‖)]
    _ = 2 * ((∫ x, ‖a x‖ ^ 2) + ∫ x, ‖b x‖ ^ 2) := by
      rw [integral_const_mul, integral_add ha hb]
    _ ≤ _ := by linarith

theorem norm_time_integrable {z : X → ℝ → X} {T M : ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn (↿z) (univ ×ˢ Icc 0 T))
    (hM : ∀ s ∈ Icc 0 T, N (z · s) ≤ M) :
    IntervalIntegrable (fun s => N (z · s)) volume 0 T := by
  let c : ℝ → ℝ := fun s => min (max s 0) T
  have hc_range (s : ℝ) : c s ∈ Icc 0 T :=
    ⟨le_min (le_max_right _ _) hT, min_le_right _ _⟩
  have hc_fix (s : ℝ) (hs : s ∈ Icc 0 T) : c s = s := by
    simp [c, max_eq_left hs.1, min_eq_left hs.2]
  have hclip : Continuous (fun q : ℝ × X => (q.2, c q.1)) := by
    dsimp [c]
    fun_prop
  have hz : Continuous (fun q : ℝ × X => z q.2 (c q.1)) :=
    continuousOn_univ.mp (hc.comp hclip.continuousOn
      (fun q _ => ⟨mem_univ _, hc_range _⟩))
  have hsquare := hz.norm.pow 2
  have he : StronglyMeasurable (fun s : ℝ => ∫ x : X, ‖z x (c s)‖ ^ 2) := by
    first
    | exact hsquare.stronglyMeasurable.integral_prod_right'
    | exact hsquare.stronglyMeasurable.integral_prod_right
    | exact hsquare.stronglyMeasurable.integral_prod_left'
    | exact hsquare.stronglyMeasurable.integral_prod_left
  have hn : Measurable (fun s : ℝ => N (fun x => z x (c s))) :=
    Real.continuous_sqrt.measurable.comp he.measurable
  have hconst : IntegrableOn (fun _ : ℝ => M) (Ioc 0 T) := by simp
  have hi : IntegrableOn (fun s : ℝ => N (fun x => z x (c s))) (Ioc 0 T) := by
    apply hconst.mono' hn.aestronglyMeasurable
    apply Eventually.of_forall
    intro s
    change |Real.sqrt _| ≤ M
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact hM _ (hc_range _)
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).2
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with s hs
  simp only [hc_fix s ⟨hs.1.le, hs.2⟩]

theorem witness_mild_distance_integrable {ν u₀ f v p} (hv : NSGlobalSol ν u₀ f v p)
    {w : X → ℝ → X} {T F : ℝ} (hT : 0 ≤ T)
    (hw : ContinuousOn (↿w) (univ ×ˢ Icc 0 T))
    (hw₂ : ∀ r ∈ Icc 0 T, MemLp (w · r) 2)
    (hF : ∀ r ∈ Icc 0 T, (∫ x, ‖w x r‖ ^ 2) ≤ F) :
    IntervalIntegrable (fun r => N (fun x => v x r - w x r)) volume 0 T := by
  obtain ⟨E, hE⟩ := hv.bounded_energy
  apply norm_time_integrable (z := fun x r => v x r - w x r)
    (M := Real.sqrt (2 * (E + F))) hT
  · have hs : (univ : Set X) ×ˢ Icc 0 T ⊆ univ ×ˢ Ici 0 :=
      fun q hq => ⟨hq.1, hq.2.1⟩
    exact (hv.velocity_smooth.continuousOn.mono hs).sub hw
  · intro r hr
    have hm := hv.square_integrable r hr.1
    have hi := (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).1 hm
    have hv₂ : Integrable (fun x => ‖v x r‖ ^ 2) := by simpa using hi
    have hw' := hw₂ r hr
    exact slice_distance_bound (a := (v · r)) (b := (w · r)) hv₂
      ((memLp_two_iff_integrable_sq_norm hw'.aestronglyMeasurable).1 hw')
      (hE r hr.1).le (hF r hr)

theorem simultaneous_cutoff_escape {ι : Type*} {a b M : ℝ} {g : ℝ → ℝ}
    {low : ι → ℝ → ℝ} {K : ι → ℝ} (hK : ∀ j, 0 ≤ K j)
    (ha : g a = 0) (hpos : ∃ t ∈ Icc a b, 0 < g t)
    (hM : ∀ t ∈ Icc a b, g t ≤ M)
    (hi : ∀ t ∈ Icc a b, IntervalIntegrable g volume a t)
    (hlow : ∀ j t, t ∈ Icc a b → low j t ≤ K j * ∫ r in a..t, g r) :
    ∃ s ∈ Ioc a b, 0 < g s ∧
      ∀ j, low j s ≤ 2 * K j * (b-a) * g s := by
  let S := g '' Icc a b
  let B := sSup S
  obtain ⟨t, ht, hgt⟩ := hpos
  have hne : S.Nonempty := ⟨_, mem_image_of_mem _ ht⟩
  have hbd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact hM r hr
  have hsup (r : ℝ) (hr : r ∈ Icc a b) : g r ≤ B :=
    le_csSup hbd (mem_image_of_mem _ hr)
  have hB := hgt.trans_le (hsup t ht)
  have hex : ∃ s ∈ Icc a b, B / 2 < g s := by
    by_contra! h
    have hh : B ≤ B / 2 := by
      apply csSup_le hne
      rintro _ ⟨r, hr, rfl⟩
      exact h r hr
    linarith
  obtain ⟨s, hs, hgs⟩ := hex
  have hgspos : 0 < g s := by linarith
  have hne' : a ≠ s := by
    rintro rfl
    linarith
  refine ⟨s, ⟨lt_of_le_of_ne hs.1 hne', hs.2⟩, hgspos, ?_⟩
  intro j
  have hI : (∫ r in a..s, g r) ≤ (s-a) * B := calc
    _ ≤ ∫ _ in a..s, B := intervalIntegral.integral_mono_on hs.1 (hi s hs)
      (continuous_const.intervalIntegrable _ _) (fun r hr => hsup r ⟨hr.1, hr.2.trans hs.2⟩)
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hp : (s-a) * B ≤ (b-a) * (2 * g s) :=
    mul_le_mul (sub_le_sub_right hs.2 a) (by linarith) hB.le (sub_nonneg.mpr (hs.1.trans hs.2))
  calc
    low j s ≤ K j * ∫ r in a..s, g r := hlow j s hs
    _ ≤ K j * ((b-a) * (2 * g s)) := mul_le_mul_of_nonneg_left (hI.trans hp) (hK j)
    _ = _ := by ring

end PressureFreeTime



end Problem
