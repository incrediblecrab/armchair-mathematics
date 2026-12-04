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

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- For a fixed shrinking profile, moving the center arbitrarily fast cannot
remove an obstruction in the pressure-free momentum tests.

At the sampled times, `s` represents `r*r'` and `b` represents `r*a'`.
`H`, `S`, and `J` give the stationary, dilation, and translation terms
against the tests. The energy test fixes the limiting dilation coefficient.
Although `b` need not converge or even be bounded, one fixed translation
vector must then satisfy *all* the limiting tests simultaneously. -/
theorem frozen_drift_of_shrinking_profile_balances {ι : Type*}
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    (r τ s : ℕ → ℝ) (a b : ℕ → V₃)
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hτ : ∀ n, 0 ≤ τ n)
    {M K ν : ℝ} (hM : 0 < M)
    (q : V₃ → (V₃ →L[ℝ] ℝ)) (hq : Integrable q)
    (φ : ι → V₃ → (V₃ →L[ℝ] ℝ)) (hφ : ∀ i, Integrable (φ i))
    (H S : ι → ℝ) (J : V₃ →ₗ[ℝ] (ι → ℝ))
    (henergy : ∀ n, M * s n + 2 * ν * K =
      2 * (r n ^ 3 * ∫ y : V₃, (q y) (f (a n + r n • y) (τ n))))
    (hmomentum : ∀ n i, H i - s n * S i - J (b n) i =
      r n ^ 3 * ∫ y : V₃, (φ i y) (f (a n + r n • y) (τ n))) :
    ∃ b₀ : V₃, ∀ i, H i + (2 * ν * K / M) * S i = J b₀ i := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hfC (n : ℕ) (x : V₃) : ‖f x (τ n)‖ ≤ C := by
    have h : ‖(↿f) (x, τ n)‖ ≤ C / (1 + ‖x‖ + τ n) ^ (0 : ℝ) := by
      simpa using hC x (τ n) (hτ n)
    simpa using h
  have hk (k : ℝ) : Tendsto (fun _ : ℕ => k) atTop (𝓝 k) := tendsto_const_nhds
  let R (g : V₃ → (V₃ →L[ℝ] ℝ)) (n : ℕ) : ℝ :=
    r n ^ 3 * ∫ y : V₃, (g y) (f (a n + r n • y) (τ n))
  have hR (g : V₃ → (V₃ →L[ℝ] ℝ)) (hg : Integrable g) :
      Tendsto (R g) atTop (𝓝 0) := by
    let B : ℝ := ∫ y : V₃, C * ‖g y‖
    have hi : Integrable (fun y => C * ‖g y‖) := hg.norm.const_mul C
    have hbound (n : ℕ) : |R g n| ≤ r n ^ 3 * B := by
      have hmajor : ∀ᵐ y ∂volume,
          ‖(g y) (f (a n + r n • y) (τ n))‖ ≤ C * ‖g y‖ :=
        Filter.Eventually.of_forall fun y => calc
          _ ≤ ‖g y‖ * ‖f (a n + r n • y) (τ n)‖ := (g y).le_opNorm _
          _ ≤ ‖g y‖ * C := mul_le_mul_of_nonneg_left (hfC n _) (norm_nonneg _)
          _ = C * ‖g y‖ := mul_comm _ _
      have hI : ‖∫ y : V₃, (g y) (f (a n + r n • y) (τ n))‖ ≤ B := by
        first
        | exact norm_integral_le_of_norm_le hi hmajor
        | exact (norm_integral_le_integral_norm _).trans
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hi hmajor)
      dsimp only [R]
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hr n).le 3)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hI)
        (pow_nonneg (hr n).le 3)
    have hB : Tendsto (fun n => r n ^ 3 * B) atTop (𝓝 0) := by
      simpa using (hr0.pow 3).mul (hk B)
    rw [Metric.tendsto_nhds] at hB ⊢
    intro ε hε
    filter_upwards [hB ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    exact (hbound n).trans_lt ((le_abs_self _).trans_lt hn)
  have he : Tendsto (fun n => M * s n + 2 * ν * K) atTop (𝓝 0) := by
    have heq : (fun n => M * s n + 2 * ν * K) = (fun n => 2 * R q n) :=
      funext henergy
    rw [heq]
    simpa using (hk 2).mul (hR q hq)
  have hs : Tendsto s atTop (𝓝 (-(2 * ν * K) / M)) := by
    have hlim : Tendsto (fun n => (M * s n + 2 * ν * K - 2 * ν * K) / M)
        atTop (𝓝 ((0 - 2 * ν * K) / M)) :=
      (he.sub (hk (2 * ν * K))).div (hk M) hM.ne'
    have heq : (fun n => (M * s n + 2 * ν * K - 2 * ν * K) / M) = s := by
      funext n
      field_simp [hM.ne'] <;> ring
    simpa only [heq, zero_sub] using hlim
  let target : ι → ℝ := fun i => H i + (2 * ν * K / M) * S i
  have hall : Tendsto (fun n => J (b n)) atTop (𝓝 target) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have heq : (fun n => H i - s n * S i - R (φ i) n) =
        (fun n => J (b n) i) := by
      funext n
      have hm : H i - s n * S i - J (b n) i = R (φ i) n := hmomentum n i
      linarith only [hm]
    have hlim : Tendsto (fun n => H i - s n * S i - R (φ i) n) atTop
        (𝓝 (H i - (-(2 * ν * K) / M) * S i - 0)) :=
      (((hk (H i)).sub (hs.mul (hk (S i)))).sub (hR (φ i) (hφ i)))
    rw [heq] at hlim
    simpa only [target, neg_div, neg_mul, sub_neg_eq_add, sub_zero] using hlim
  letI : FiniteDimensional ℝ J.range := by
    first
    | infer_instance
    | apply Module.Finite.of_surjective J.rangeRestrict
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
  have hclosed : IsClosed (J.range : Set (ι → ℝ)) := by
    first | exact J.range.closed_of_finiteDimensional | exact?
  have hmem : target ∈ J.range := hclosed.mem_of_tendsto hall
    (Filter.Eventually.of_forall fun n => show J (b n) ∈ J.range from ⟨b n, rfl⟩)
  obtain ⟨b₀, hb₀⟩ := hmem
  exact ⟨b₀, fun i => (congrFun hb₀ i).symm⟩



end Problem
