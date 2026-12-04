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

set_option maxHeartbeats 2000000 in
/-- The bound is uniform in the truncation radius. -/
theorem cubic_cutoff_pressure_commutator
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure μ]
    (y : EuclideanSpace ℝ (Fin 3))
    {φ k : EuclideanSpace ℝ (Fin 3) → ℝ} (hφm : Measurable φ) (hkm : Measurable k)
    (hφ : ∀ x, 0 ≤ φ x) {L κ M ε : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hM : 0 ≤ M) (hε : 0 < ε)
    (hlip : ∀ x, |φ x - φ y| ≤ L * dist x y)
    (hkernel : ∀ x, |k x| * dist x y ^ 3 ≤ κ)
    (hcut : ∀ x, dist x y < ε → k x = 0)
    (hmass : ∀ r : ℝ, 0 < r → (μ (Metric.ball y r)).toReal ≤ M * r ^ 3) :
    Integrable (fun x => |φ x ^ 3 - φ y ^ 3| * |k x|) μ ∧
    (∫ x, |φ x ^ 3 - φ y ^ 3| * |k x| ∂μ) ≤
      56 * κ * M * φ y ^ 3 + 7 * κ * L ^ 3 * (μ univ).toReal := by
  classical
  let G := fun x => |φ x ^ 3 - φ y ^ 3| * |k x|
  let a := φ y / L
  let D := 7 * L * φ y ^ 2 * κ
  let F := 7 * L ^ 3 * κ
  have ha₀ : 0 ≤ a := div_nonneg (hφ y) hL.le
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hG (x) : 0 ≤ G x := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hzero (x) (hx : dist x y < ε) : G x = 0 := by simp [G, hcut x hx]
  have hpoly (x) {q : ℝ} (hb : φ y ≤ q) (hd : L * dist x y ≤ q) :
      |φ x ^ 3 - φ y ^ 3| ≤ (L * dist x y) * (7 * q ^ 2) := by
    have hx₀ := hφ x
    have hy₀ := hφ y
    have hq := hy₀.trans hb
    have hxq : φ x ≤ 2 * q := by
      linarith [(le_abs_self (φ x - φ y)).trans (hlip x)]
    have hp : φ x ^ 2 + φ x * φ y + φ y ^ 2 ≤ 7 * q ^ 2 := by
      nlinarith only [pow_le_pow_left₀ hx₀ hxq 2, pow_le_pow_left₀ hy₀ hb 2,
        mul_le_mul hxq hb hy₀ (by linarith : (0 : ℝ) ≤ 2 * q)]
    rw [show φ x ^ 3 - φ y ^ 3 =
        (φ x - φ y) * (φ x ^ 2 + φ x * φ y + φ y ^ 2) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ φ x ^ 2 + φ x * φ y + φ y ^ 2)]
    exact mul_le_mul (hlip x) hp (by positivity) (mul_nonneg hL.le dist_nonneg)
  have hnear (x) (hx : dist x y ≤ a) : G x * dist x y ^ 2 ≤ D := by
    have hd : L * dist x y ≤ φ y := by
      have hh := (le_div_iff₀ hL).mp hx
      linarith only [hh]
    calc
      _ ≤ ((L * dist x y) * (7 * φ y ^ 2) * |k x|) * dist x y ^ 2 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hpoly x le_rfl hd) (abs_nonneg _)) (sq_nonneg _)
      _ = (7 * L * φ y ^ 2) * (|k x| * dist x y ^ 3) := by ring
      _ ≤ D := mul_le_mul_of_nonneg_left (hkernel x) (by positivity)
  have hfar (x) (hx : a ≤ dist x y) : G x ≤ F := by
    have hb : φ y ≤ L * dist x y := by
      have hh := (div_le_iff₀ hL).mp hx
      linarith only [hh]
    calc
      _ ≤ (L * dist x y) * (7 * (L * dist x y) ^ 2) * |k x| :=
        mul_le_mul_of_nonneg_right (hpoly x hb le_rfl) (abs_nonneg _)
      _ = (7 * L ^ 3) * (|k x| * dist x y ^ 3) := by ring
      _ ≤ F := mul_le_mul_of_nonneg_left (hkernel x) (by positivity)
  have ig : Integrable G μ := by
    have hm : Measurable G := by dsimp only [G]; fun_prop
    refine (integrable_const (μ := μ) (max F (D / ε ^ 2))).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hG x)]
    by_cases he : dist x y < ε
    · rw [hzero x he]
      exact hF.trans (le_max_left _ _)
    by_cases hx : dist x y ≤ a
    · refine le_trans ?_ (le_max_right _ _)
      apply (le_div_iff₀ (by positivity : 0 < ε ^ 2)).mpr
      exact (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hε.le (le_of_not_gt he) 2) (hG x)).trans (hnear x hx)
    exact (hfar x (lt_of_not_ge hx).le).trans (le_max_left _ _)
  refine ⟨ig, ?_⟩
  have splitBound (s b : Set (EuclideanSpace ℝ (Fin 3))) (hs : MeasurableSet s)
      (hb : MeasurableSet b) (hsb : s ⊆ b) {c : ℝ} (hc : 0 ≤ c)
      (hg : ∀ x ∈ b \ s, G x ≤ c) :
      (∫ x in b, G x ∂μ) ≤ (∫ x in s, G x ∂μ) + (μ b).toReal * c := by
    have hd : Disjoint s (b \ s) := Set.disjoint_left.mpr (by
      intro x hx hx'; exact hx'.2 hx)
    have hu : s ∪ (b \ s) = b := by
      ext x
      by_cases hx : x ∈ s
      · simp [hx, hsb hx]
      · simp [hx]
    have hi : (∫ x in s ∪ (b \ s), G x ∂μ) =
        (∫ x in s, G x ∂μ) + ∫ x in b \ s, G x ∂μ :=
      setIntegral_union hd (hb.diff hs) ig.integrableOn ig.integrableOn
    rw [hu] at hi
    rw [hi]
    refine add_le_add le_rfl ?_
    have hμ : μ (b \ s) ≤ μ b := by
      apply measure_mono
      intro x hx
      exact hx.1
    calc
      _ ≤ ∫ _ in b \ s, c ∂μ :=
        setIntegral_mono_on ig.integrableOn (integrable_const _).integrableOn (hb.diff hs) hg
      _ = (μ (b \ s)).toReal * c := by simp [Measure.real, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (ENNReal.toReal_mono (measure_ne_top μ b) hμ) hc
  have small : ∀ n : ℕ, ∀ r : ℝ, 0 < r → r ≤ a → r ≤ (2 : ℝ) ^ n * ε →
      (∫ x in Metric.ball y r, G x ∂μ) ≤ 8 * D * M * r := by
    intro n
    induction n with
    | zero =>
      intro r hr _ hn
      have hre : r ≤ ε := by simpa using hn
      have hz : (∫ x in Metric.ball y r, G x ∂μ) =
          ∫ _ in Metric.ball y r, (0 : ℝ) ∂μ := by
        apply setIntegral_congr_fun measurableSet_ball
        intro x hx
        exact hzero x ((Metric.mem_ball.mp hx).trans_le hre)
      rw [hz, integral_zero]
      positivity
    | succ n ih =>
      intro r hr hra hn
      have hhalf : r / 2 ≤ r := by linarith
      have ihr := ih (r / 2) (by positivity) (hhalf.trans hra) (by
        rw [pow_succ] at hn
        linarith only [hn])
      have hshell : ∀ x ∈ Metric.ball y r \ Metric.ball y (r / 2),
          G x ≤ D / (r / 2) ^ 2 := by
        intro x hx
        have hxd : r / 2 ≤ dist x y :=
          le_of_not_gt (fun h => hx.2 (Metric.mem_ball.mpr h))
        apply (le_div_iff₀ (by positivity : 0 < (r / 2) ^ 2)).mpr
        exact (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hxd 2) (hG x)).trans
          (hnear x ((Metric.mem_ball.mp hx.1).le.trans hra))
      calc
        _ ≤ _ := splitBound (Metric.ball y (r / 2)) (Metric.ball y r)
          measurableSet_ball measurableSet_ball (Metric.ball_subset_ball hhalf)
          (by positivity : 0 ≤ D / (r / 2) ^ 2) hshell
        _ ≤ 8 * D * M * (r / 2) + (M * r ^ 3) * (D / (r / 2) ^ 2) :=
          add_le_add ihr (mul_le_mul_of_nonneg_right (hmass r hr) (by positivity))
        _ = _ := by field_simp [hr.ne'] <;> ring
  have hlocal : (∫ x in Metric.ball y a, G x ∂μ) ≤ 8 * D * M * a := by
    rcases ha₀.eq_or_lt with hz | ha
    · simp [← hz]
    · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (a / ε) (show (1 : ℝ) < 2 by norm_num)
      exact small n a ha le_rfl ((div_lt_iff₀ hε).mp hn).le
  have ht := splitBound (Metric.ball y a) univ measurableSet_ball MeasurableSet.univ
    (Set.subset_univ _) hF (by
      intro x hx
      exact hfar x (le_of_not_gt fun h => hx.2 (Metric.mem_ball.mpr h)))
  rw [setIntegral_univ] at ht
  calc
    _ ≤ _ := ht
    _ ≤ 8 * D * M * a + (μ univ).toReal * F := add_le_add hlocal le_rfl
    _ = _ := by dsimp only [D, a, F]; field_simp [hL.ne'] <;> ring

/-- The commutator itself is absolutely integrable: no principal value or
assumption that the kernel vanishes near the diagonal is needed. -/
theorem cubic_cutoff_pressure_commutator_untruncated
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [IsFiniteMeasure μ]
    (y : EuclideanSpace ℝ (Fin 3))
    {φ k : EuclideanSpace ℝ (Fin 3) → ℝ} (hφm : Measurable φ) (hkm : Measurable k)
    (hφ : ∀ x, 0 ≤ φ x) {L κ M : ℝ}
    (hL : 0 < L) (hκ : 0 ≤ κ) (hM : 0 ≤ M)
    (hlip : ∀ x, |φ x - φ y| ≤ L * dist x y)
    (hkernel : ∀ x, |k x| * dist x y ^ 3 ≤ κ)
    (hmass : ∀ r : ℝ, 0 < r → (μ (Metric.ball y r)).toReal ≤ M * r ^ 3) :
    Integrable (fun x => |φ x ^ 3 - φ y ^ 3| * |k x|) μ ∧
    (∫ x, |φ x ^ 3 - φ y ^ 3| * |k x| ∂μ) ≤
      56 * κ * M * φ y ^ 3 + 7 * κ * L ^ 3 * (μ univ).toReal := by
  classical
  let G := fun x => |φ x ^ 3 - φ y ^ 3| * |k x|
  let B := 56 * κ * M * φ y ^ 3 + 7 * κ * L ^ 3 * (μ univ).toReal
  let S (n : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | 1 ≤ (n.succ : ℝ) * dist x y}
  let H (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) := if x ∈ S n then G x else 0
  have hS (n : ℕ) : MeasurableSet (S n) := by
    dsimp only [S]
    exact measurableSet_le measurable_const (by fun_prop)
  have hg : Measurable G := by dsimp only [G]; fun_prop
  have hg₀ (x) : 0 ≤ G x := mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hH₀ (n x) : 0 ≤ H n x := by
    by_cases hx : x ∈ S n <;> simp [H, hx, hg₀]
  have hHm (n : ℕ) : Measurable (H n) := Measurable.ite (hS n) hg measurable_const
  have cut (n : ℕ) : Integrable (H n) μ ∧ (∫ x, H n x ∂μ) ≤ B := by
    let kn := fun x => if x ∈ S n then k x else 0
    have hkn : Measurable kn := Measurable.ite (hS n) hkm measurable_const
    have hk' (x) : |kn x| * dist x y ^ 3 ≤ κ := by
      by_cases hx : x ∈ S n
      · simpa [kn, hx] using hkernel x
      · simpa [kn, hx] using hκ
    have hc' (x) (hx : dist x y < 1 / (n.succ : ℝ)) : kn x = 0 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < (n.succ : ℝ))).mp hx
      have hx' : x ∉ S n := by
        change ¬ 1 ≤ (n.succ : ℝ) * dist x y
        simpa only [mul_comm] using (not_le_of_gt hh)
      simp [kn, hx']
    have hh := cubic_cutoff_pressure_commutator (μ := μ) y hφm hkn hφ hL hκ hM
      (by positivity : 0 < 1 / (n.succ : ℝ)) hlip hk' hc' hmass
    have heq : (fun x => |φ x ^ 3 - φ y ^ 3| * |kn x|) = H n := by
      funext x
      by_cases hx : x ∈ S n <;> simp [G, H, kn, hx]
    rw [heq] at hh
    exact hh
  have hmono : Monotone (fun (n : ℕ) x => ENNReal.ofReal (H n x)) := by
    intro m n hmn x
    apply ENNReal.ofReal_le_ofReal
    by_cases hx : x ∈ S m
    · have hmx : 1 ≤ (m.succ : ℝ) * dist x y := hx
      have hcast : (m.succ : ℝ) ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_le_succ hmn
      have hnx : x ∈ S n := hmx.trans (mul_le_mul_of_nonneg_right hcast dist_nonneg)
      simp [H, hx, hnx]
    · calc
        H m x = 0 := if_neg hx
        _ ≤ H n x := hH₀ n x
  have hsup (x) : ENNReal.ofReal (G x) = ⨆ n : ℕ, ENNReal.ofReal (H n x) := by
    apply le_antisymm
    · by_cases hxy : x = y
      · simp [hxy, G]
      have hd := dist_pos.mpr hxy
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / dist x y)
      have hnx : x ∈ S n := by
        change 1 ≤ (n.succ : ℝ) * dist x y
        have hh := (div_lt_iff₀ hd).mp hn
        rw [Nat.cast_succ]
        nlinarith only [hh, hd]
      calc
        _ = ENNReal.ofReal (H n x) := by simp [H, hnx]
        _ ≤ _ := le_iSup (fun j : ℕ => ENNReal.ofReal (H j x)) n
    · refine iSup_le fun n => ENNReal.ofReal_le_ofReal ?_
      by_cases hx : x ∈ S n <;> simp [H, hx, hg₀]
  have hb : (∫⁻ x, ENNReal.ofReal (G x) ∂μ) ≤ ENNReal.ofReal B := by
    calc
      _ = ∫⁻ x, ⨆ n : ℕ, ENNReal.ofReal (H n x) ∂μ := by
        exact lintegral_congr hsup
      _ = ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal (H n x) ∂μ :=
        lintegral_iSup (fun n => ENNReal.measurable_ofReal.comp (hHm n)) hmono
      _ ≤ _ := by
        refine iSup_le fun n => ?_
        have h0 : ∀ᵐ x ∂μ, 0 ≤ H n x := Filter.Eventually.of_forall (hH₀ n)
        rw [← ofReal_integral_eq_lintegral_ofReal (cut n).1 h0]
        exact ENNReal.ofReal_le_ofReal (cut n).2
  have eg (x) : ‖G x‖ₑ = ENNReal.ofReal (G x) := by
    rw [← ofReal_norm_eq_enorm, Real.norm_eq_abs, abs_of_nonneg (hg₀ x)]
  have ig : Integrable G μ := by
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    change (∫⁻ x, ‖G x‖ₑ ∂μ) < ⊤
    simp_rw [eg]
    exact hb.trans_lt (by simp)
  refine ⟨ig, ?_⟩
  have hB : 0 ≤ B := by
    have hy := hφ y
    dsimp only [B]
    positivity
  change (∫ x, G x ∂μ) ≤ B
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hg₀)
    hg.aestronglyMeasurable]
  simpa only [ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono (by simp : ENNReal.ofReal B ≠ ⊤) hb



end Problem
