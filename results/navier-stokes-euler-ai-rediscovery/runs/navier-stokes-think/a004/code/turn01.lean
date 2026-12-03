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

open MeasureTheory Set
open scoped Interval

/-- If terminal shell energy exceeds both a threshold and the discounted old
energy by a factor `q`, there is a terminal interval entirely above threshold
on which signed input, after paying half the dissipation and normalizing by
the instantaneous energy, has integral at least `log q`. -/
theorem terminal_shell_relative_flux_budget
    {a b H q β : ℝ} (hab : a < b) (hH : 0 < H) (hq : 1 < q) (hβ : 0 ≤ β)
    {E E' D J : ℝ → ℝ}
    (hE : ContinuousOn E (Icc a b)) (hE' : ContinuousOn E' (Icc a b))
    (hD : ContinuousOn D (Icc a b)) (hJ : ContinuousOn J (Icc a b))
    (hder : ∀ s ∈ Ioo a b, HasDerivAt E (E' s) s)
    (hbal : ∀ s ∈ Icc a b, E' s + D s ≤ J s)
    (hdamp : ∀ s ∈ Icc a b, β * E s ≤ D s / 2)
    (hend : q * H ≤ E b)
    (hold : q * E a ≤ E b * Real.exp (β * (b - a))) :
    ∃ c ∈ Ico a b, (∀ s ∈ Ioc c b, H < E s) ∧
      Real.log q ≤ ∫ s in c..b, (J s - D s / 2) / E s := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hbH : H < E b := by
    nlinarith only [mul_pos (sub_pos.mpr hq) hH, hend]
  have cross (s : ℝ) (hs : s ∈ Icc a b) (hle : E s ≤ H) :
      ∃ z ∈ Icc s b, E z = H := by
    exact intermediate_value_Icc hs.2 (hE.mono (Icc_subset_Icc hs.1 le_rfl))
      (show H ∈ Icc (E s) (E b) from ⟨hle, hbH.le⟩)

  let S := insert a (Icc a b ∩ E ⁻¹' ({H} : Set ℝ))
  have hroots : IsCompact (Icc a b ∩ E ⁻¹' ({H} : Set ℝ)) := by
    first
    | exact isCompact_Icc.inter_preimage hE isClosed_singleton
    | exact isCompact_Icc.of_isClosed_subset
        (isClosed_Icc.inter_preimage hE isClosed_singleton) inter_subset_left
    | have hp : IsClosed ((fun y : Icc a b => E (y : ℝ)) ⁻¹' ({H} : Set ℝ)) :=
        isClosed_singleton.preimage (continuousOn_iff_continuous_restrict.mp hE)
      have hi := hp.isCompact.image
        (continuous_subtype_val : Continuous ((↑) : Icc a b → ℝ))
      have heq : ((↑) : Icc a b → ℝ) ''
          ((fun y : Icc a b => E (y : ℝ)) ⁻¹' ({H} : Set ℝ)) =
          Icc a b ∩ E ⁻¹' ({H} : Set ℝ) := by
        ext x
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact ⟨y.property, hy⟩
        · rintro ⟨hx, hy⟩
          exact ⟨⟨x, hx⟩, hy, rfl⟩
      rwa [heq] at hi
  have hS : IsCompact S := hroots.insert a
  have hne : S.Nonempty := ⟨a, Or.inl rfl⟩
  obtain ⟨c, hc, hlast⟩ := hS.exists_isMaxOn hne
    (continuous_id.continuousOn : ContinuousOn (fun z : ℝ => z) S)
  have hcases : c = a ∨ (c ∈ Icc a b ∧ E c = H) := hc
  have lastRoot (z : ℝ) (hz : z ∈ Icc a b) (he : E z = H) : z ≤ c := by
    have hzS : z ∈ S := Or.inr ⟨hz, he⟩
    first
    | exact hlast hzS
    | exact hlast z hzS
    | exact (isMaxOn_iff.mp hlast) z hzS
  have hac : a ≤ c := hcases.elim (fun h => h.ge) (fun h => h.1.1)
  have hcb : c < b := by
    rcases hcases with h | ⟨hm, he⟩
    · simpa only [h] using hab
    · apply lt_of_le_of_ne hm.2
      intro heq
      rw [heq] at he
      exact hbH.ne he.symm
  have hhigh : ∀ s ∈ Ioc c b, H < E s := by
    intro s hs
    by_contra! hsmall
    have has := hac.trans hs.1.le
    obtain ⟨z, hz, he⟩ := cross s ⟨has, hs.2⟩ hsmall
    exact (not_lt_of_ge (lastRoot z ⟨has.trans hz.1, hz.2⟩ he)) (hs.1.trans_le hz.1)
  have hEc : H ≤ E c := by
    by_contra! hsmall
    obtain ⟨z, hz, he⟩ := cross c ⟨hac, hcb.le⟩ hsmall.le
    have heq := le_antisymm (lastRoot z ⟨hac.trans hz.1, hz.2⟩ he) hz.1
    rw [heq] at he
    exact hsmall.ne he
  have hpos (s : ℝ) (hs : s ∈ Icc c b) : 0 < E s := by
    rcases eq_or_lt_of_le hs.1 with h | h
    · simpa only [← h] using hH.trans_le hEc
    · exact hH.trans (hhigh s ⟨h, hs.2⟩)
  have hnz (s : ℝ) (hs : s ∈ Icc c b) : E s ≠ 0 := (hpos s hs).ne'
  have hsub : Icc c b ⊆ Icc a b := Icc_subset_Icc hac le_rfl
  have toII {g : ℝ → ℝ} (hg : ContinuousOn g (Icc c b)) :
      IntervalIntegrable g volume c b := by
    first
    | exact hg.intervalIntegrable_of_Icc hcb.le
    | apply ContinuousOn.intervalIntegrable
      simpa only [uIcc_of_le hcb.le] using hg
  have hgi : IntervalIntegrable (fun s => E' s / E s + β) volume c b :=
    toII (((hE'.mono hsub).div (hE.mono hsub) hnz).add continuousOn_const)
  have hji : IntervalIntegrable (fun s => (J s - D s / 2) / E s) volume c b := by
    apply toII
    exact ((hJ.mono hsub).sub ((hD.mono hsub).div continuousOn_const
      (fun _ _ => (by norm_num : (2 : ℝ) ≠ 0)))).div (hE.mono hsub) hnz

  have hΦ : ContinuousOn (fun s => Real.log (E s) + β * s) (Icc c b) :=
    ((hE.mono hsub).log hnz).add (continuousOn_const.mul continuousOn_id)
  have hΦ' (s : ℝ) (hs : s ∈ Ioo c b) :
      HasDerivAt (fun r => Real.log (E r) + β * r) (E' s / E s + β) s := by
    have h₁ := (hder s ⟨hac.trans_lt hs.1, hs.2⟩).log (hnz s ⟨hs.1.le, hs.2.le⟩)
    have h₂ : HasDerivAt (fun r : ℝ => β * r) β s := by
      simpa using (hasDerivAt_id s).const_mul β
    convert h₁.add h₂ using 1 <;> ring
  have hFTC : (∫ s in c..b, E' s / E s + β) =
      (Real.log (E b) + β * b) - (Real.log (E c) + β * c) := by
    first
    | exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcb.le hΦ hΦ' hgi
    | exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hcb.le hΦ
        (fun s hs => (hΦ' s hs).hasDerivWithinAt) hgi
  refine ⟨c, ⟨hac, hcb⟩, hhigh, ?_⟩
  calc
    Real.log q ≤ (Real.log (E b) + β * b) - (Real.log (E c) + β * c) := by
      rcases hcases with h | ⟨_, he⟩
      · subst c
        have ha0 := hH.trans_le hEc
        have hi := Real.log_le_log (mul_pos hq0 ha0) hold
        rw [Real.log_mul hq0.ne' ha0.ne',
          Real.log_mul (hH.trans hbH).ne' (Real.exp_pos _).ne', Real.log_exp] at hi
        linarith only [hi]
      · have hi := Real.log_le_log (mul_pos hq0 hH) hend
        rw [Real.log_mul hq0.ne' hH.ne'] at hi
        rw [he]
        linarith only [hi, mul_nonneg hβ (sub_nonneg.mpr hcb.le)]
    _ = (∫ s in c..b, E' s / E s + β) := hFTC.symm
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hcb.le hgi hji
      intro s hs
      apply (le_div_iff₀ (hpos s hs)).2
      rw [add_mul, div_mul_cancel₀ _ (hnz s hs)]
      linarith only [hbal s (hsub hs), hdamp s (hsub hs)]



end Problem
