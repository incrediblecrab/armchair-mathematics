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

open MeasureTheory
open scoped BigOperators

private theorem shell_cube_lip {x y h : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hh : 0 ≤ h) (hd : x - y ≤ h) :
    x^3 ≤ y^3 + (3/2 : ℝ)*h*(x^2 + y^2) := by
  have h₁ := mul_le_mul_of_nonneg_right hd
    (show 0 ≤ x^2 + x*y + y^2 by positivity)
  nlinarith only [h₁, mul_nonneg hh (sq_nonneg (x-y))]

private theorem dyadic_cube_step {a z y B X Y : ℝ}
    (ha : 0 ≤ a) (hz : 0 ≤ z) (hy : 0 ≤ y) (hB : 0 ≤ B)
    (he : z^2 ≤ a^2 + y^2/2)
    (hf : X ≤ Y + (3/2 : ℝ)*B*a*(z^2 + y^2/2)) :
    X + 3*B*z^3 ≤ Y + 3*B*y^3 + 6*B*a^3 := by
  have young (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      3*u*v^2 ≤ u^3 + 2*v^3 := by
    nlinarith only [mul_nonneg (show 0 ≤ u+2*v by linarith) (sq_nonneg (u-v))]
  have h₁ : 3*z^3 ≤ 4*a^3 + 2*y^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left he hz, young z a hz ha, young z y hz hy]
  have h₂ : (3/2 : ℝ)*a*(z^2 + y^2/2) ≤ 2*a^3 + y^3 := by
    nlinarith only [mul_le_mul_of_nonneg_left he ha, young a y ha hy]
  linarith only [hf, mul_le_mul_of_nonneg_left h₁ hB, mul_le_mul_of_nonneg_left h₂ hB]

theorem finite_shell_L3 {α V : Type*} [MeasurableSpace α] [NormedAddCommGroup V]
    {μ : Measure α} (n : ℕ) (w : ℕ → α → V) (q a : ℕ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (hq : ∀ i ≤ n, 0 ≤ q i) (ha : ∀ i < n, 0 ≤ a i)
    (hd : ∀ i < n, q (i+1) = 2*q i) (hend : ∀ x, w n x = 0)
    (h₂ : ∀ i ≤ n, Integrable (fun x => ‖w i x‖^2) μ)
    (h₃ : ∀ i ≤ n, Integrable (fun x => ‖w i x‖^3) μ)
    (hbern : ∀ i < n, ∀ᵐ x ∂μ, ‖w i x - w (i+1) x‖ ≤ B*q i*a i)
    (horth : ∀ i < n, q i * (∫ x, ‖w i x‖^2 ∂μ) ≤
      a i^2 + q i * (∫ x, ‖w (i+1) x‖^2 ∂μ)) :
    (∫ x, ‖w 0 x‖^3 ∂μ) ≤ 6*B * ∑ i ∈ Finset.range n, a i^3 := by
  let E (i : ℕ) := ∫ x, ‖w i x‖^2 ∂μ
  let F (i : ℕ) := ∫ x, ‖w i x‖^3 ∂μ
  let z (i : ℕ) := Real.sqrt (q i * E i)
  have hz (i : ℕ) : 0 ≤ z i := Real.sqrt_nonneg _
  have hs (i : ℕ) (hi : i ≤ n) : z i ^ 2 = q i * E i :=
    Real.sq_sqrt (mul_nonneg (hq i hi) (integral_nonneg fun x => sq_nonneg _))
  have step (i : ℕ) (hi : i < n) :
      F i + 3*B*z i^3 ≤ F (i+1) + 3*B*z (i+1)^3 + 6*B*a i^3 := by
    have hj : i+1 ≤ n := hi
    let H := B*q i*a i
    have hH : 0 ≤ H := mul_nonneg (mul_nonneg hB (hq i hi.le)) (ha i hi)
    have hsum : Integrable (fun x => ‖w i x‖^2 + ‖w (i+1) x‖^2) μ :=
      (h₂ i hi.le).add (h₂ (i+1) hj)
    have hscaled : Integrable
        (fun x => ((3/2 : ℝ)*H) * (‖w i x‖^2 + ‖w (i+1) x‖^2)) μ :=
      hsum.const_mul _
    have inc : F i ≤ F (i+1) + ((3/2 : ℝ)*H)*(E i + E (i+1)) := calc
      _ ≤ ∫ x, ‖w (i+1) x‖^3 + ((3/2 : ℝ)*H)*(‖w i x‖^2 + ‖w (i+1) x‖^2) ∂μ := by
        apply integral_mono_ae (h₃ i hi.le) ((h₃ (i+1) hj).add hscaled)
        filter_upwards [hbern i hi] with x hx
        change ‖w i x‖^3 ≤ ‖w (i+1) x‖^3 + (3/2 : ℝ)*H*(‖w i x‖^2 + ‖w (i+1) x‖^2)
        exact shell_cube_lip (norm_nonneg _) (norm_nonneg _) hH
          ((norm_sub_norm_le (w i x) (w (i+1) x)).trans hx)
      _ = _ := by
        rw [integral_add (h₃ (i+1) hj) hscaled, integral_const_mul,
          integral_add (h₂ i hi.le) (h₂ (i+1) hj)]
    apply dyadic_cube_step (ha i hi) (hz i) (hz (i+1)) hB
    · rw [hs i hi.le, hs (i+1) hj, hd i hi]
      have he : q i * E i ≤ a i^2 + q i * E (i+1) := horth i hi
      linarith only [he]
    · rw [hs i hi.le, hs (i+1) hj, hd i hi]
      unfold H at inc
      convert inc using 1 <;> ring
  have partial_bound (k : ℕ) (hk : k ≤ n) :
      F 0 + 3*B*z 0^3 ≤ F k + 3*B*z k^3 + 6*B * ∑ i ∈ Finset.range k, a i^3 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith only [ih (by omega), step k (by omega)]
  have ht := partial_bound n le_rfl
  have hFn : F n = 0 := by simp [F, hend]
  have hzn : z n = 0 := by simp [z, E, hend]
  rw [hFn, hzn] at ht
  change F 0 ≤ _
  linarith only [ht, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hB)
    (pow_nonneg (hz 0) 3)]

theorem shell_cost_with_cutoff {ι : Type*} (s : Finset ι) (q b : ι → ℝ)
    (R : ℝ) {M : ℝ} (hM : 0 ≤ M) (hb : ∀ i ∈ s, 0 ≤ b i)
    (he : ∑ i ∈ s, b i ^ 2 ≤ M ^ 2) :
    ∑ i ∈ s, (Real.sqrt (q i) * b i)^3 ≤ (Real.sqrt R * M)^3 +
      ∑ i ∈ s, (if R ≤ q i then (Real.sqrt (q i) * b i)^3 else 0) := by
  let a (i : ι) := Real.sqrt (q i) * b i
  let high (i : ι) := if R ≤ q i then a i^3 else 0
  let D := Real.sqrt R ^ 3 * M
  have hD : 0 ≤ D := mul_nonneg (pow_nonneg (Real.sqrt_nonneg R) 3) hM
  have point (i : ι) (hi : i ∈ s) : a i^3 ≤ D*b i^2 + high i := by
    by_cases h : R ≤ q i
    · rw [show high i = a i^3 from if_pos h]
      exact le_add_of_nonneg_left (mul_nonneg hD (sq_nonneg (b i)))
    · rw [show high i = 0 from if_neg h, add_zero]
      have hbi : b i ≤ M := (sq_le_sq₀ (hb i hi) hM).mp
        ((Finset.single_le_sum (f := fun j => b j^2)
          (fun j (_ : j ∈ s) => sq_nonneg (b j)) hi).trans he)
      have hq := pow_le_pow_left₀ (Real.sqrt_nonneg (q i))
        (Real.sqrt_le_sqrt (le_of_lt (lt_of_not_ge h))) 3
      change (Real.sqrt (q i)*b i)^3 ≤ (Real.sqrt R ^ 3 * M)*b i^2
      rw [mul_pow]
      calc
        _ ≤ Real.sqrt R ^ 3 * b i^3 :=
          mul_le_mul_of_nonneg_right hq (pow_nonneg (hb i hi) 3)
        _ ≤ _ := by
          nlinarith only [mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbi (sq_nonneg (b i)))
            (pow_nonneg (Real.sqrt_nonneg R) 3)]
  change ∑ i ∈ s, a i^3 ≤ (Real.sqrt R*M)^3 + ∑ i ∈ s, high i
  calc
    _ ≤ ∑ i ∈ s, (D*b i^2 + high i) := Finset.sum_le_sum point
    _ = D*(∑ i ∈ s, b i^2) + ∑ i ∈ s, high i := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ D*M^2 + ∑ i ∈ s, high i :=
      add_le_add_left (mul_le_mul_of_nonneg_left he hD) _ |>.trans_eq (add_comm _ _)
    _ = _ := by dsimp [D]; ring



end Problem
