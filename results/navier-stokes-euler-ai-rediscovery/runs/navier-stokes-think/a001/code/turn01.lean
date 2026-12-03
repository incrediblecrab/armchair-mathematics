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

open Set MeasureTheory

/-- A scalar Fourier-mild blowup obstruction. In `hmild`, the substitution
`q = √(r - s)` removes the heat kernel's time singularity. Unboundedness forces
the stated rate at every earlier time, without a continuation hypothesis. -/
theorem fourier_mild_blowup_rate
    {W : ℝ → ℝ} {T F c : ℝ} (hF : 0 ≤ F) (hc : 0 < c)
    (hW : ContinuousOn W (Ico 0 T))
    (hn : ∀ s ∈ Ico 0 T, 0 ≤ W s)
    (hmild : ∀ t r : ℝ, 0 ≤ t → t ≤ r → r < T →
      W r ≤ W t + (r - t) * F +
        c * (∫ q in (0 : ℝ)..Real.sqrt (r - t), W (r - q ^ 2) ^ 2))
    (hunbounded : ∀ t ∈ Ico 0 T, ∀ M : ℝ, ∃ r ∈ Ico t T, M ≤ W r) :
    ∀ t ∈ Ico 0 T, 1 ≤ 4 * c * Real.sqrt (T - t) * (W t + (T - t) * F) := by
  intro t ht
  by_contra! hsmall
  let B := c * Real.sqrt (T - t)
  have hB : 0 < B := mul_pos hc (Real.sqrt_pos.2 (sub_pos.2 ht.2))
  let L := 1 / (2 * B)
  have hL : 0 < L := by dsimp only [L]; positivity
  have hlin : W t + (T - t) * F < L / 2 := by
    apply (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    change (W t + (T - t) * F) * 2 < 1 / (2 * B)
    apply (lt_div_iff₀ (by positivity : 0 < 2 * B)).2
    calc
      _ = 4 * c * Real.sqrt (T - t) * (W t + (T - t) * F) := by
        dsimp only [B]
        ring
      _ < 1 := hsmall
  have hstart : W t ≤ L := by
    linarith only [hlin, hL, mul_nonneg (sub_nonneg.2 ht.2.le) hF]
  obtain ⟨r, hr, hbig⟩ := hunbounded t ht L
  have htr : ContinuousOn W (Icc t r) :=
    hW.mono fun y hy => ⟨ht.1.trans hy.1, lt_of_le_of_lt hy.2 hr.2⟩

  -- Take the first crossing: the mild integral only sees times up to that crossing.
  let S : Set (Icc t r) := {y | W (y : ℝ) = L}
  have hclosed : IsClosed S := by
    have h : Continuous (fun y : Icc t r => W (y : ℝ)) :=
      continuousOn_iff_continuous_restrict.mp htr
    exact isClosed_eq h continuous_const
  have hne : S.Nonempty := by
    obtain ⟨y, hy, heq⟩ := intermediate_value_Icc hr.1 htr
      (show L ∈ Icc (W t) (W r) from ⟨hstart, hbig⟩)
    exact ⟨⟨y, hy⟩, heq⟩
  obtain ⟨z, hz, hzmin⟩ := hclosed.isCompact.exists_isLeast hne
  have hzval : W (z : ℝ) = L := hz
  have hcap (y : ℝ) (hy : y ∈ Icc t (z : ℝ)) : W y ≤ L := by
    by_contra! h
    have hty : ContinuousOn W (Icc t y) :=
      htr.mono fun a ha => ⟨ha.1, ha.2.trans (hy.2.trans z.2.2)⟩
    obtain ⟨u, hu, huv⟩ := intermediate_value_Icc hy.1 hty
      (show L ∈ Icc (W t) (W y) from ⟨hstart, h.le⟩)
    have huJ : u ∈ Icc t r := ⟨hu.1, hu.2.trans (hy.2.trans z.2.2)⟩
    have hzu : (z : ℝ) ≤ u := hzmin (show (⟨u, huJ⟩ : Icc t r) ∈ S from huv)
    have heqy : y = (z : ℝ) := le_antisymm hy.2 (hzu.trans hu.2)
    exact (lt_irrefl L) (by simpa only [heqy, hzval] using h)

  let d := Real.sqrt ((z : ℝ) - t)
  have hd : 0 ≤ d := Real.sqrt_nonneg _
  have hd2 : d ^ 2 = (z : ℝ) - t := Real.sq_sqrt (sub_nonneg.2 z.2.1)
  have htime (q : ℝ) (hq : q ∈ Icc 0 d) : (z : ℝ) - q ^ 2 ∈ Icc t (z : ℝ) := by
    have hp := pow_le_pow_left₀ hq.1 hq.2 2
    constructor <;> linarith only [hp, hd2, sq_nonneg q]
  have hcomp : ContinuousOn (fun q : ℝ => W ((z : ℝ) - q ^ 2)) (Icc 0 d) := by
    have hp : ContinuousOn (fun q : ℝ => (z : ℝ) - q ^ 2) (Icc 0 d) := by fun_prop
    exact htr.comp hp fun q hq => ⟨(htime q hq).1, (htime q hq).2.trans z.2.2⟩
  have hint : IntervalIntegrable (fun q : ℝ => W ((z : ℝ) - q ^ 2) ^ 2) volume 0 d := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hd]
    exact hcomp.pow 2
  have hi : (∫ q in (0 : ℝ)..d, W ((z : ℝ) - q ^ 2) ^ 2) ≤ d * L ^ 2 := by
    calc
      _ ≤ ∫ _q in (0 : ℝ)..d, L ^ 2 := by
        apply intervalIntegral.integral_mono_on hd hint intervalIntegrable_const
        intro q hq
        have hqt := htime q hq
        exact pow_le_pow_left₀
          (hn _ ⟨ht.1.trans hqt.1, lt_of_le_of_lt (hqt.2.trans z.2.2) hr.2⟩)
          (hcap _ hqt) 2
      _ = _ := by simp [intervalIntegral.integral_const, smul_eq_mul]

  have hdiff : (z : ℝ) - t ≤ T - t := sub_le_sub_right (z.2.2.trans hr.2.le) t
  have hdT : d ≤ Real.sqrt (T - t) := Real.sqrt_le_sqrt hdiff
  have hcost : c * (∫ q in (0 : ℝ)..d, W ((z : ℝ) - q ^ 2) ^ 2) ≤ B * L ^ 2 := by
    calc
      _ ≤ c * (d * L ^ 2) := mul_le_mul_of_nonneg_left hi hc.le
      _ ≤ c * (Real.sqrt (T - t) * L ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdT (sq_nonneg L)) hc.le
      _ = _ := by dsimp only [B]; ring
  have hBL : B * L = 1 / 2 := by
    dsimp only [L]
    field_simp [hB.ne'] <;> ring
  have hquad : B * L ^ 2 = L / 2 := calc
    _ = (B * L) * L := by ring
    _ = _ := by rw [hBL]; ring
  have he := hmild t (z : ℝ) ht.1 z.2.1 (lt_of_le_of_lt z.2.2 hr.2)
  change W (z : ℝ) ≤ W t + ((z : ℝ) - t) * F +
    c * (∫ q in (0 : ℝ)..d, W ((z : ℝ) - q ^ 2) ^ 2) at he
  rw [hzval] at he
  linarith only [he, hlin, hcost, hquad, mul_le_mul_of_nonneg_right hdiff hF]



end Problem
