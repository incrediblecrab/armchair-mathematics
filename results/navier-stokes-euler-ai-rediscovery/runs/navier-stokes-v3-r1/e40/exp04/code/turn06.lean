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
open scoped ENNReal NNReal Topology

theorem profile_hellinger_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g h : Ω → ℝ} (hg : Integrable g μ) (hh : Integrable h μ)
    (hgn : ∀ x, 0 ≤ g x) (hhn : ∀ x, 0 ≤ h x) :
    (∫ x, Real.sqrt (g x * h x) ∂μ) ≤
      Real.sqrt (∫ x, min (g x) (h x) ∂μ) *
      Real.sqrt ((∫ x, g x ∂μ) + ∫ x, h x ∂μ) := by
  let m := fun x => min (g x) (h x)
  let M := fun x => max (g x) (h x)
  have hmn (x) : 0 ≤ m x := le_min (hgn x) (hhn x)
  have hMn (x) : 0 ≤ M x := (hgn x).trans (le_max_left _ _)
  have hMb (x) : M x ≤ g x + h x :=
    max_le (le_add_of_nonneg_right (hhn x)) (le_add_of_nonneg_left (hgn x))
  have hm : Integrable m μ := by
    apply hg.mono'
    · exact (hg.1.aemeasurable.min hh.1.aemeasurable).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      change ‖m x‖ ≤ g x
      rw [Real.norm_of_nonneg (hmn x)]
      exact min_le_left _ _
  have hM : Integrable M μ := by
    apply (hg.add hh).mono'
    · exact (hg.1.aemeasurable.max hh.1.aemeasurable).aestronglyMeasurable
    · refine .of_forall fun x => ?_
      change ‖M x‖ ≤ g x + h x
      rw [Real.norm_of_nonneg (hMn x)]
      exact hMb x
  have hL {u : Ω → ℝ} (hu : Integrable u μ) (hn : ∀ x, 0 ≤ u x) :
      MemLp (fun x => Real.sqrt (u x)) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
    apply (memLp_two_iff_integrable_sq_norm
      (Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable)).2
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Real.sq_sqrt (hn _), Function.comp_apply] using hu
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg
    (μ := μ) (p := (2 : ℝ)) (q := (2 : ℝ)) (by constructor <;> norm_num)
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (m x))
    (Filter.Eventually.of_forall fun x => Real.sqrt_nonneg (M x))
    (hL hm hmn) (hL hM hMn)
  simp only [Real.rpow_two, Real.sq_sqrt (hmn _), Real.sq_sqrt (hMn _),
    ← Real.sqrt_eq_rpow] at hCS
  have hid (x : Ω) : Real.sqrt (g x * h x) = Real.sqrt (m x) * Real.sqrt (M x) := by
    rw [← Real.sqrt_mul (hmn x)]
    rcases le_total (g x) (h x) with ha | ha <;> simp [m, M, ha, mul_comm]
  simp_rw [hid]
  apply hCS.trans
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  rw [← integral_add hg hh]
  exact integral_mono hM (hg.add hh) hMb

theorem profile_rpow_small_base {x a b : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (ha : 0 < a) (hab : a ≤ b) : x ^ b ≤ x ^ a := by
  rcases hx.eq_or_lt with he | he
  · rw [← he, Real.zero_rpow ha.ne', Real.zero_rpow (ha.trans_le hab).ne']
  · exact Real.rpow_le_rpow_of_exponent_ge he hx' hab

theorem profile_unit_defect {s w p : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hw : 1 - s ≤ w) (hw' : w ≤ 1 + s) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |w ^ p - 1 - s ^ p| ≤ 3 * s ^ (p / 2) := by
  have hw0 : 0 ≤ w := by linarith
  have hu : w ^ p ≤ (1+s)^2 := calc
    _ ≤ (1+s)^p := Real.rpow_le_rpow hw0 hw' (by linarith)
    _ ≤ (1+s)^(2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hp'
    _ = _ := Real.rpow_two _
  have hl : (1-s)^2 ≤ w^p := calc
    _ = (1-s)^(2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ (1-s)^p := profile_rpow_small_base (by linarith) (by linarith) (by linarith) hp'
    _ ≤ _ := Real.rpow_le_rpow (by linarith) hw (by linarith)
  have hsp : s^p ≤ s := by
    simpa using profile_rpow_small_base hs hs' zero_lt_one hp
  have hsh : s ≤ s^(p/2) := by
    simpa using profile_rpow_small_base hs hs' (show 0 < p/2 by linarith)
      (show p/2 ≤ 1 by linarith)
  rw [abs_le]
  constructor <;> nlinarith [Real.rpow_nonneg hs p, mul_nonneg hs (sub_nonneg.mpr hs')]

theorem profile_power_defect_ordered {a b d p : ℝ} (hb : 0 ≤ b) (hba : b ≤ a)
    (hd : a-b ≤ d) (hd' : d ≤ a+b) (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |d^p - a^p - b^p| ≤ 3 * Real.sqrt (a^p * b^p) := by
  rcases (hb.trans hba).eq_or_lt with he | ha
  · have hb' : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    simp [← he, hb', hd0, Real.zero_rpow (show p ≠ 0 by linarith)]
  let s := b/a
  let w := d/a
  have hs : 0 ≤ s := div_nonneg hb ha.le
  have hs' : s ≤ 1 := (div_le_one ha).mpr hba
  have hw : 1-s ≤ w := by dsimp [w,s]; rw [le_div_iff₀ ha]; field_simp [ha.ne']; nlinarith
  have hw' : w ≤ 1+s := by dsimp [w,s]; rw [div_le_iff₀ ha]; field_simp [ha.ne']; nlinarith
  have hw0 : 0 ≤ w := by linarith
  have hb' : b = a*s := by dsimp [s]; field_simp
  have hd0 : d = a*w := by dsimp [w]; field_simp
  have h := mul_le_mul_of_nonneg_left (profile_unit_defect hs hs' hw hw' hp hp')
    (Real.rpow_nonneg ha.le p)
  have hsqrt : Real.sqrt (s ^ p) = s^(p/2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hs]
    congr 1 <;> ring
  calc
    |d^p-a^p-b^p| = a^p * |w^p-1-s^p| := by
      conv_lhs => rw [hd0, hb', Real.mul_rpow ha.le hw0, Real.mul_rpow ha.le hs,
        show a^p*w^p-a^p-a^p*s^p = a^p*(w^p-1-s^p) by ring, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg ha.le p)]
    _ ≤ _ := h
    _ = 3 * Real.sqrt (a^p*b^p) := by
      conv_rhs => rw [hb', Real.mul_rpow ha.le hs, ← mul_assoc, ← sq,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg ha.le p), hsqrt]
      ring

theorem profile_power_defect {E : Type*} [NormedAddCommGroup E] (x y : E)
    {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2) :
    |‖x+y‖^p - ‖x‖^p - ‖y‖^p| ≤ 3 * Real.sqrt (‖x‖^p * ‖y‖^p) := by
  have hl (a b : E) : ‖a‖ - ‖b‖ ≤ ‖a+b‖ := by
    have h := norm_add_le (a+b) (-b)
    simpa only [add_neg_cancel_right, norm_neg, sub_le_iff_le_add] using h
  rcases le_total ‖y‖ ‖x‖ with h | h
  · exact profile_power_defect_ordered (norm_nonneg y) h (hl x y) (norm_add_le x y) hp hp'
  · have hh := profile_power_defect_ordered (norm_nonneg x) h (hl y x) (norm_add_le y x) hp hp'
    rwa [add_comm y x, sub_sub, add_comm (‖y‖^p), ← sub_sub, mul_comm (‖y‖^p)] at hh

theorem profile_cost_error {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {u v : Ω → E} {p : ℝ} (hp : 1 ≤ p) (hp' : p ≤ 2)
    (hu : Integrable (fun z => ‖u z‖ ^ p) μ) (hv : Integrable (fun z => ‖v z‖ ^ p) μ)
    (hm : AEStronglyMeasurable (fun z => ‖u z + v z‖ ^ p) μ) :
    |(∫ z, ‖u z + v z‖ ^ p ∂μ) - (∫ z, ‖u z‖ ^ p ∂μ) - (∫ z, ‖v z‖ ^ p ∂μ)| ≤
      3 * ∫ z, Real.sqrt (‖u z‖ ^ p * ‖v z‖ ^ p) ∂μ := by
  let g := fun z => ‖u z‖ ^ p
  let h := fun z => ‖v z‖ ^ p
  let s := fun z => ‖u z + v z‖ ^ p
  let a := fun z => Real.sqrt (g z * h z)
  have hgn (z) : 0 ≤ g z := Real.rpow_nonneg (norm_nonneg _) _
  have hhn (z) : 0 ≤ h z := Real.rpow_nonneg (norm_nonneg _) _
  have ha (z) : a z ≤ g z + h z := by
    apply (Real.sqrt_le_iff).2
    exact ⟨add_nonneg (hgn _) (hhn _), by nlinarith [sq_nonneg (g z), sq_nonneg (h z),
      mul_nonneg (hgn z) (hhn z)]⟩
  have hi : Integrable a μ := by
    apply (hu.add hv).mono'
    · exact Real.continuous_sqrt.comp_aestronglyMeasurable (hu.1.mul hv.1)
    · refine .of_forall fun z => ?_
      change ‖a z‖ ≤ g z + h z
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact ha z
  have he (z) : |s z - g z - h z| ≤ 3 * a z := profile_power_defect _ _ hp hp'
  have hs : Integrable s μ := by
    apply ((hu.add hv).const_mul (4 : ℝ)).mono' hm
    refine .of_forall fun z => ?_
    change ‖s z‖ ≤ 4 * (g z + h z)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    linarith [(abs_le.mp (he z)).2, ha z]
  change |(∫ z, s z ∂μ) - (∫ z, g z ∂μ) - (∫ z, h z ∂μ)| ≤ 3 * ∫ z, a z ∂μ
  calc
    _ = ‖∫ z, s z - g z - h z ∂μ‖ := by
      rw [integral_sub (hs.sub hu) hv, integral_sub hs hu, Real.norm_eq_abs]
    _ ≤ ∫ z, ‖s z - g z - h z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, 3 * a z ∂μ := integral_mono ((hs.sub hu).sub hv).norm
      (hi.const_mul _) (fun z => (Real.norm_eq_abs _).symm ▸ he z)
    _ = _ := integral_const_mul _ _

theorem profile_cost_limit {Ω E ι : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    {μ : Measure Ω} {l : Filter ι} {u : Ω → E} {v : ι → Ω → E} {p H : ℝ}
    (hp : 1 ≤ p) (hp' : p ≤ 2) (hu : Integrable (fun z => ‖u z‖ ^ p) μ)
    (hv : ∀ᶠ i in l, Integrable (fun z => ‖v i z‖ ^ p) μ)
    (hm : ∀ᶠ i in l, AEStronglyMeasurable (fun z => ‖u z + v i z‖ ^ p) μ)
    (hc : ∀ᶠ i in l, (∫ z, ‖v i z‖ ^ p ∂μ) = H)
    (hcross : Tendsto (fun i => ∫ z, Real.sqrt (‖u z‖ ^ p * ‖v i z‖ ^ p) ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ z, ‖u z + v i z‖ ^ p ∂μ) l (𝓝 ((∫ z, ‖u z‖ ^ p ∂μ) + H)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := ((tendsto_const_nhds (x := (3 : ℝ))).mul hcross)
  have hlt := ht.eventually_lt_const (show 3 * (0 : ℝ) < ε by simpa using hε)
  filter_upwards [hlt, hv, hm, hc] with i hi hvi hmi hci
  rw [Real.dist_eq, ← sub_sub, ← hci]
  exact (profile_cost_error hp hp' hu hvi hmi).trans_lt hi

theorem profile_correction_ball {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (Φ : E → E) {δ : ℝ} (hδ : 0 ≤ δ) (hzero : ‖Φ 0‖ ≤ δ)
    (hlip : ∀ x y, ‖x‖ ≤ 2*δ → ‖y‖ ≤ 2*δ →
      ‖Φ x - Φ y‖ ≤ (1/2 : ℝ) * ‖x-y‖) :
    ∃ w, Φ w = w ∧ ‖w‖ ≤ 2*δ := by
  let S := Metric.closedBall (0 : E) (2*δ)
  have hS (x : E) : x ∈ S ↔ ‖x‖ ≤ 2*δ := by simp [S, Metric.mem_closedBall, dist_zero_right]
  have h0 : (0 : E) ∈ S := (hS _).2 (by simpa using (show 0 ≤ 2*δ by positivity))
  letI : Nonempty S := ⟨⟨0,h0⟩⟩
  letI : CompleteSpace S := Metric.isClosed_closedBall.completeSpace_coe
  let Ψ : S → S := fun x => ⟨Φ x, (hS _).2 (by
    have h := hlip x 0 ((hS _).1 x.property) ((hS _).1 h0)
    rw [sub_zero] at h
    have ht := norm_add_le (Φ x - Φ 0) (Φ 0)
    rw [sub_add_cancel] at ht
    linarith [(hS _).1 x.property])⟩
  have hc : ContractingWith (1/2 : ℝ≥0) Ψ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    change dist (Φ x) (Φ y) ≤ ((1/2 : ℝ≥0) : ℝ) * dist (x : E) (y : E)
    simpa [dist_eq_norm] using hlip x y ((hS _).1 x.property) ((hS _).1 y.property)
  let w := ContractingWith.fixedPoint Ψ hc
  refine ⟨w.val, ?_, (hS _).1 w.property⟩
  exact congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt Ψ hc)

#check Real.sqrt_le_iff
#check Filter.Tendsto.eventually_lt_const
#check ContractingWith.fixedPoint_isFixedPt
#check StronglyMeasurable.comp_measurable
#check StronglyMeasurable.const_smul
#check Measurable.pow_const



end Problem
