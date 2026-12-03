import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p


-- from e01/library/l00
theorem AdmissibleInit.deriv_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m u₀) 2 := by
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hf := ContDiff.continuous_iteratedFDeriv hm h.cinf
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  obtain ⟨C, hC⟩ := h.rapid_decay m 2
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hw.const_mul (C ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h₂ : (1 + ‖x‖) ^ (2 : ℝ) = (1 + ‖x‖) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 2
  have h₄ : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 4
  have hb := hC x
  rw [h₂] at hb
  change ‖‖iteratedFDeriv ℝ m u₀ x‖ ^ 2‖ ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), h₄]
  calc
    ‖iteratedFDeriv ℝ m u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

-- from e01/library/l01
theorem AdmissibleInit.deriv_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2 :=
  (h.deriv_memLp_two m).norm

-- from e01/library/l02
theorem AdmissibleInit.velocity_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : MemLp (fun x => ‖u₀ x‖) 2 := by
  simpa only [norm_iteratedFDeriv_zero] using h.deriv_norm_memLp_two 0

-- from e01/library/l03
theorem AdmissibleInit.energy_integrable
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : Integrable (fun x => ‖u₀ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq h.cinf.continuous.norm.aestronglyMeasurable).1
    h.velocity_norm_memLp_two

namespace CircleCascade

theorem crossing_pressure_impulse {r u F : ℝ → ℝ} {a b G : ℝ}
    (hab : a ≤ b) (hG : G ≠ 0)
    (hr : ∀ t ∈ uIcc a b, 0 < r t)
    (hu : ∀ t ∈ uIcc a b, HasDerivAt r (u t) t)
    (ha : ∀ t ∈ uIcc a b, HasDerivAt u (G ^ 2 / r t ^ 3 - F t) t)
    (hF : ContinuousOn F (uIcc a b)) :
    |G| / r b ≤ Real.sqrt (u a ^ 2 + (G / r a) ^ 2) + ∫ t in a..b, |F t| := by
  let W := fun t => Real.sqrt (u t ^ 2 + (G / r t) ^ 2)
  have hpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < u t ^ 2 + (G / r t) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (div_ne_zero hG (hr t ht).ne'))
  have hWpos (t : ℝ) (ht : t ∈ uIcc a b) : 0 < W t := Real.sqrt_pos.2 (hpos t ht)
  have hQ (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun s => u s ^ 2 + (G / r s) ^ 2) (-(2 * u t * F t)) t := by
    convert ((ha t ht).pow 2).add
      (((hasDerivAt_const t G).div (hu t ht) (hr t ht).ne').pow 2) using 1
    all_goals first | rfl | (field_simp [(hr t ht).ne'] <;> ring)
  have hW (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt W (-u t * F t / W t) t := by
    have hn : Real.sqrt (u t ^ 2 + (G / r t) ^ 2) ≠ 0 := (hWpos t ht).ne'
    convert (Real.hasDerivAt_sqrt (hpos t ht).ne').comp t (hQ t ht) using 1
    all_goals first | rfl | (simp only [W] <;> field_simp [hn] <;> ring)
  have hbnd (t : ℝ) : |u t| ≤ W t ∧ |G / r t| ≤ W t := by
    constructor
    · calc
        |u t| = Real.sqrt (u t ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ W t := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    · calc
        |G / r t| = Real.sqrt ((G / r t) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ W t := Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))
  have hrate (t : ℝ) (ht : t ∈ uIcc a b) : -u t * F t / W t ≤ |F t| := by
    apply (div_le_iff₀ (hWpos t ht)).2
    calc
      -u t * F t ≤ |-u t * F t| := le_abs_self _
      _ = |u t| * |F t| := by rw [abs_mul, abs_neg]
      _ ≤ W t * |F t| := mul_le_mul_of_nonneg_right (hbnd t).1 (abs_nonneg _)
      _ = _ := mul_comm _ _
  have cu : ContinuousOn u (uIcc a b) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have cw : ContinuousOn W (uIcc a b) := fun t ht => (hW t ht).continuousAt.continuousWithinAt
  have ck : ContinuousOn (fun t => -u t * F t / W t) (uIcc a b) :=
    (cu.neg.mul hF).div cw (fun t ht => (hWpos t ht).ne')
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hW ck.intervalIntegrable
  have hm : 0 ≤ ∫ t in a..b, |F t| - (-u t * F t / W t) :=
    intervalIntegral.integral_nonneg hab (fun t ht =>
      sub_nonneg.mpr (hrate t (by rwa [uIcc_of_le hab])))
  rw [intervalIntegral.integral_sub hF.abs.intervalIntegrable ck.intervalIntegrable, hi] at hm
  have hb := (hbnd b).2
  rw [abs_div, abs_of_pos (hr b right_mem_uIcc)] at hb
  change |G| / r b ≤ W a + _
  linarith only [hm, hb]

end CircleCascade



end Problem
