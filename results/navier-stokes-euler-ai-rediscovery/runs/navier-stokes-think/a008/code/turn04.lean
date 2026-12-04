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

open ContDiff Set InnerProductSpace MeasureTheory
open scoped RealInnerProductSpace

section
local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private theorem cutoff_dir_smooth {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V₃ → W} (hg : ContDiff ℝ ∞ g) (d : V₃) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ g x d) := by
  have h : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  fun_prop

private theorem cutoff_dir_compact {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : V₃ → W} (hg : HasCompactSupport g) (d : V₃) :
    HasCompactSupport (fun x => fderiv ℝ g x d) := by
  let ev : (V₃ →L[ℝ] W) → W := fun A => A d
  change HasCompactSupport (ev ∘ fderiv ℝ g)
  exact (hg.fderiv ℝ).comp_left (show ev 0 = 0 from rfl)

private theorem cutoff_sq_compact {g : V₃ → ℝ} (hg : HasCompactSupport g) :
    HasCompactSupport (fun x => g x ^ 2) := by
  change HasCompactSupport ((fun r : ℝ => r ^ 2) ∘ g)
  exact hg.comp_left (show (0 : ℝ) ^ 2 = 0 by norm_num)

private theorem cutoff_integral_directional_zero
    (F : V₃ → ℝ) (d : V₃) (hF : ContDiff ℝ ∞ F) (hK : HasCompactSupport F) :
    (∫ x : V₃, fderiv ℝ F x d) = 0 := by
  have hd : Differentiable ℝ F := hF.differentiable (by simp)
  have hi : Integrable F := hF.continuous.integrable_of_hasCompactSupport hK
  have hid : Integrable (fun x => fderiv ℝ F x d) :=
    (cutoff_dir_smooth hF d).continuous.integrable_of_hasCompactSupport
      (cutoff_dir_compact hK d)
  have h1 : Differentiable ℝ (fun _ : V₃ => (1 : ℝ)) := differentiable_const _
  have i₀ : Integrable (fun x => (1 : ℝ) * F x) := by simpa using hi
  have i₁ : Integrable (fun x => (1 : ℝ) * fderiv ℝ F x d) := by simpa using hid
  have i₂ : Integrable (fun x => fderiv ℝ (fun _ : V₃ => (1 : ℝ)) x d * F x) := by simp
  suffices h : (∫ x : V₃, (1 : ℝ) * fderiv ℝ F x d) =
      -(∫ x : V₃, fderiv ℝ (fun _ : V₃ => (1 : ℝ)) x d * F x) by simpa using h
  apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable <;>
    first | assumption | solve_by_elim

set_option maxHeartbeats 1000000 in
theorem integral_cutoff_directional_dissipation
    (u : V₃ → V₃) (χ : V₃ → ℝ) (d : V₃)
    (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ) :
    (∫ x : V₃,
      χ x ^ 2 * ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y d) x d⟫_ℝ
        + ‖fderiv ℝ (fun y => χ y • u y) x d‖ ^ 2
        - (fderiv ℝ χ x d) ^ 2 * ‖u x‖ ^ 2) = 0 := by
  let w : V₃ → V₃ := fun y => fderiv ℝ u y d
  have hw : ContDiff ℝ ∞ w := cutoff_dir_smooth hu d
  let F : V₃ → ℝ := fun y => χ y * (χ y * ⟪u y, w y⟫_ℝ)
  have hF : ContDiff ℝ ∞ F := hχ.mul (hχ.mul (hu.inner ℝ hw))
  have hK : HasCompactSupport F := hk.mul_right
  calc
    _ = ∫ x : V₃, fderiv ℝ F x d := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      have hc : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const d
      have line {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
          {g : V₃ → W} (hg : DifferentiableAt ℝ g x) :
          HasDerivAt (fun s : ℝ => g (x + s • d)) (fderiv ℝ g x d) 0 := by
        have hg' : DifferentiableAt ℝ g (x + (0 : ℝ) • d) := by simpa using hg
        simpa [Function.comp_def] using hg'.hasFDerivAt.comp_hasDerivAt 0 hc
      have lu := line (hu.differentiable (by simp) x)
      have lw := line (hw.differentiable (by simp) x)
      have lχ := line (hχ.differentiable (by simp) x)
      have li : HasDerivAt
          (fun s : ℝ => ⟪u (x + s • d), w (x + s • d)⟫_ℝ)
          (⟪u x, fderiv ℝ w x d⟫_ℝ + ⟪w x, w x⟫_ℝ) 0 := by
        simpa [w, add_comm, real_inner_comm] using lu.inner ℝ lw
      have eF := (lχ.mul (lχ.mul li)).unique (line (hF.differentiable (by simp) x))
      have hχu : ContDiff ℝ ∞ (fun y => χ y • u y) := hχ.smul hu
      have eu := (lχ.smul lu).unique (line (hχu.differentiable (by simp) x))
      simp only [zero_smul, add_zero, Pi.mul_apply] at eF eu
      change χ x ^ 2 * ⟪u x, fderiv ℝ w x d⟫_ℝ
        + ‖fderiv ℝ (fun y => χ y • u y) x d‖ ^ 2
        - (fderiv ℝ χ x d) ^ 2 * ‖u x‖ ^ 2 = fderiv ℝ F x d
      rw [← eF, ← eu]
      simp only [w, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm] <;> ring
    _ = 0 := cutoff_integral_directional_zero F d hF hK

-- For the three coordinate directions the sum is the viscous work plus
-- the dissipation of χu. Only the undifferentiated velocity needs a global bound.
set_option maxHeartbeats 1500000 in
theorem cutoff_viscous_error_le_energy
    {ι : Type*} [Fintype ι] (d : ι → V₃) (u : V₃ → V₃) (χ : V₃ → ℝ)
    (hu : ContDiff ℝ ∞ u) (hχ : ContDiff ℝ ∞ χ) (hk : HasCompactSupport χ)
    (h₂ : MemLp (fun x => ‖u x‖) 2) (L : ℝ)
    (hL : ∀ x, ∑ i, (fderiv ℝ χ x (d i)) ^ 2 ≤ L ^ 2) :
    (∑ i, ((∫ x : V₃,
        χ x ^ 2 * ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (d i)) x (d i)⟫_ℝ)
      + ∫ x : V₃, ‖fderiv ℝ (fun y => χ y • u y) x (d i)‖ ^ 2))
      ∈ Icc 0 (L ^ 2 * ∫ x : V₃, ‖u x‖ ^ 2) := by
  classical
  let z : V₃ → V₃ := fun x => χ x • u x
  have hz : ContDiff ℝ ∞ z := hχ.smul hu
  have hkz : HasCompactSupport z := by
    first
    | exact hk.smul_right
    | exact hk.smul_right u
    | apply (show IsCompact (tsupport χ) from hk).of_isClosed_subset (isClosed_tsupport z)
      apply closure_mono
      intro x hx hx0
      exact hx (by change χ x • u x = 0; rw [hx0, zero_smul])
  let a (i : ι) (x : V₃) :=
    χ x ^ 2 * ⟪u x, fderiv ℝ (fun y => fderiv ℝ u y (d i)) x (d i)⟫_ℝ
  let b (i : ι) (x : V₃) := ‖fderiv ℝ z x (d i)‖ ^ 2
  let c (i : ι) (x : V₃) := (fderiv ℝ χ x (d i)) ^ 2 * ‖u x‖ ^ 2
  have ia (i : ι) : Integrable (a i) := by
    have hdd := cutoff_dir_smooth (cutoff_dir_smooth hu (d i)) (d i)
    have ha : Continuous (a i) := (hχ.continuous.pow 2).mul (hu.inner ℝ hdd).continuous
    have hka : HasCompactSupport (a i) := (cutoff_sq_compact hk).mul_right
    exact ha.integrable_of_hasCompactSupport hka
  have ib (i : ι) : Integrable (b i) := by
    have hb : Continuous (b i) := (cutoff_dir_smooth hz (d i)).continuous.norm.pow 2
    have hkb : HasCompactSupport (b i) := by
      change HasCompactSupport ((fun y : V₃ => ‖y‖ ^ 2) ∘ (fun x => fderiv ℝ z x (d i)))
      exact (cutoff_dir_compact hkz (d i)).comp_left (show ‖(0 : V₃)‖ ^ 2 = 0 by simp)
    exact hb.integrable_of_hasCompactSupport hkb
  have ic (i : ι) : Integrable (c i) := by
    have hc : Continuous (c i) :=
      ((cutoff_dir_smooth hχ (d i)).continuous.pow 2).mul (hu.continuous.norm.pow 2)
    have hkc : HasCompactSupport (c i) :=
      (cutoff_sq_compact (cutoff_dir_compact hk (d i))).mul_right
    exact hc.integrable_of_hasCompactSupport hkc
  have he (i : ι) : (∫ x, a i x) + (∫ x, b i x) = ∫ x, c i x := by
    have h := integral_cutoff_directional_dissipation u χ (d i) hu hχ hk
    change (∫ x : V₃, a i x + b i x - c i x) = 0 at h
    rw [integral_sub ((ia i).add (ib i)) (ic i), integral_add (ia i) (ib i)] at h
    exact sub_eq_zero.mp h
  have hs (s : Finset ι) :
      Integrable (fun x : V₃ => ∑ i ∈ s, c i x) ∧
        (∫ x : V₃, ∑ i ∈ s, c i x) = ∑ i ∈ s, ∫ x : V₃, c i x := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact ⟨(ic j).add ih.1, by rw [integral_add (ic j) ih.1, ih.2]⟩
  have hsum : (∑ i, ((∫ x, a i x) + ∫ x, b i x)) = ∑ i, ∫ x, c i x :=
    Finset.sum_congr rfl fun i _ => he i
  have huI : Integrable (fun x : V₃ => ‖u x‖ ^ 2) := by
    simpa only [norm_norm] using
      (memLp_two_iff_integrable_sq_norm hu.continuous.norm.aestronglyMeasurable).mp h₂
  change (∑ i, ((∫ x, a i x) + ∫ x, b i x)) ∈ Icc 0 _
  rw [hsum, ← (hs Finset.univ).2]
  constructor
  · apply integral_nonneg
    intro x
    exact Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  · calc
      (∫ x : V₃, ∑ i, c i x) ≤ ∫ x : V₃, L ^ 2 * ‖u x‖ ^ 2 := by
        apply integral_mono (hs Finset.univ).1 (huI.const_mul _)
        intro x
        simpa only [c, Finset.sum_mul] using
          mul_le_mul_of_nonneg_right (hL x) (sq_nonneg ‖u x‖)
      _ = _ := by rw [integral_const_mul]

end



end Problem
