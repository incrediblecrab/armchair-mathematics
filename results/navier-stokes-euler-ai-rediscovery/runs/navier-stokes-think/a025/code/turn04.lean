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

open Set
open scoped InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- The antisymmetric spatial derivative of the force, evaluated on `(e,d)`. -/
noncomputable def profileCurlProbe (f : V₃ → ℝ → V₃) (e d x : V₃) (t : ℝ) : ℝ :=
  let A := iteratedFDerivWithin ℝ 1 (↿f) (univ ×ˢ Ici 0) (x, t)
  inner ℝ (A (fun _ => (e, (0 : ℝ)))) d - inner ℝ (A (fun _ => (d, (0 : ℝ)))) e

private theorem profileCurlProbe_bound {f : V₃ → ℝ → V₃}
    (hf : AdmissibleForce f) (e d : V₃) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x t, 0 ≤ t → |profileCurlProbe f e d x t| ≤ B := by
  obtain ⟨C, hC⟩ := hf.decay 1 0
  let L (u : V₃) := ‖(u, (0 : ℝ))‖
  have hL (u : V₃) : 0 ≤ L u := norm_nonneg _
  let M := max C 0
  have hM : 0 ≤ M := le_max_right _ _
  refine ⟨M * L e * ‖d‖ + M * L d * ‖e‖,
    add_nonneg (mul_nonneg (mul_nonneg hM (hL e)) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hM (hL d)) (norm_nonneg _)), ?_⟩
  intro x t ht
  let A := iteratedFDerivWithin ℝ 1 (↿f) (univ ×ˢ Ici 0) (x, t)
  have hc : ‖A‖ ≤ C := by simpa [A] using hC x t ht
  have hop (u : V₃) : ‖A (fun _ => (u, (0 : ℝ)))‖ ≤ M * L u := by
    have hh : ‖A (fun _ => (u, (0 : ℝ)))‖ ≤ ‖A‖ * ∏ _i : Fin 1, L u :=
      A.le_opNorm _
    calc
      _ ≤ ‖A‖ * L u := by simpa using hh
      _ ≤ _ := mul_le_mul_of_nonneg_right (hc.trans (le_max_left _ _)) (hL u)
  have hi (u w : V₃) :
      ‖inner ℝ (A (fun _ => (u, (0 : ℝ)))) w‖ ≤ M * L u * ‖w‖ :=
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hop u) (norm_nonneg _))
  change |inner ℝ (A (fun _ => (e, (0 : ℝ)))) d -
    inner ℝ (A (fun _ => (d, (0 : ℝ)))) e| ≤ _
  rw [← Real.norm_eq_abs]
  exact (norm_sub_le _ _).trans (add_le_add (hi e d) (hi d e))

/-- A finite-time shrinking fixed profile must pass a joint critical-value test.
In the normalized vorticity balance, `ω z` is a scalar vorticity component
and `J z` its stretching plus viscous production. At *every* critical point
of *every* tested component, production must equal the same strictly positive
multiple of vorticity. A zero critical value must have zero production too.
The common multiplier also determines the squared-radius speed up to order `r⁴`. -/
theorem shrinking_vorticity_critical_values
    {ι : Type*} (e d : ι → V₃) (ω J : ι → V₃ → ℝ)
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    {r u : ℝ → ℝ} {a : ℝ → V₃} {drift : ℝ → V₃ → V₃}
    {T : ℝ} (hT : 0 < T) (hr : Continuous r) (hr0 : 0 < r 0) (hrT : r T = 0)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt r (u t) t)
    {z₀ : ι} {q : V₃} (hq : HasFDerivAt (ω z₀) 0 q) (hq0 : ω z₀ q ≠ 0)
    (hbal : ∀ t ∈ Ioo 0 T, ∀ z y,
      -(2 * r t * u t) * ω z y + fderiv ℝ (ω z) y (drift t y) =
        J z y + (r t)^4 * profileCurlProbe f (e z) (d z) (a t + r t • y) t) :
    ∃ λ₀ : ℝ, 0 < λ₀ ∧
      (∀ z y, HasFDerivAt (ω z) 0 y → J z y = λ₀ * ω z y) ∧
      ∃ K : ℝ, 0 ≤ K ∧
        (∀ t ∈ Ioo 0 T, |2 * r t * u t + λ₀| ≤ K * (r t)^4) ∧
        ∀ t ∈ Ico 0 T, ∃ s ∈ Ioo t T,
          |(r t)^2 / (T - t) - λ₀| ≤ K * (r s)^4 := by
  classical
  choose B hB hforce using fun z => profileCurlProbe_bound hf (e z) (d z)
  have hraw (t : ℝ) (ht : t ∈ Ioo 0 T) (z : ι) (y : V₃)
      (hy : HasFDerivAt (ω z) 0 y) :
      |(2 * r t * u t) * ω z y + J z y| ≤ B z * (r t)^4 := by
    have hb := hbal t ht z y
    rw [hy.fderiv] at hb
    simp only [ContinuousLinearMap.zero_apply, add_zero] at hb
    have he : (2 * r t * u t) * ω z y + J z y =
        -((r t)^4 * profileCurlProbe f (e z) (d z) (a t + r t • y) t) := by
      linarith only [hb]
    rw [he, abs_neg, abs_mul, abs_of_nonneg (show 0 ≤ (r t)^4 by positivity)]
    calc
      _ ≤ (r t)^4 * B z :=
        mul_le_mul_of_nonneg_left (hforce z _ _ ht.1.le) (by positivity)
      _ = _ := mul_comm _ _
  let λ₀ := J z₀ q / ω z₀ q
  let K := B z₀ / |ω z₀ q|
  have ha : 0 < |ω z₀ q| := abs_pos.mpr hq0
  have hK : 0 ≤ K := div_nonneg (hB _) ha.le
  have hλq : λ₀ * ω z₀ q = J z₀ q := div_mul_cancel₀ _ hq0
  have hspeed (t : ℝ) (ht : t ∈ Ioo 0 T) :
      |2 * r t * u t + λ₀| ≤ K * (r t)^4 := calc
    _ = |(2 * r t * u t) * ω z₀ q + J z₀ q| / |ω z₀ q| := by
      apply (eq_div_iff ha.ne').2
      rw [← abs_mul, add_mul, hλq]
    _ ≤ (B z₀ * (r t)^4) / |ω z₀ q| :=
      div_le_div_of_nonneg_right (hraw t ht z₀ q hq) ha.le
    _ = _ := by dsimp only [K]; ring
  have hr2 : Continuous (fun t => (r t)^2) := hr.pow 2
  have hsq (t : ℝ) (ht : t ∈ Ioo 0 T) :
      HasDerivAt (fun s => (r s)^2) (2 * r t * u t) t := by
    convert (hd t ht).pow 2 using 1 <;> norm_num <;> ring
  have hpos : 0 < λ₀ := by
    by_contra! hneg
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)
      ).exists_bound_of_continuousOn hr2.continuousOn
    let D := K * R
    let G (t : ℝ) := Real.exp (D * t) * (r t)^2
    have hcG : Continuous G := by dsimp only [G]; fun_prop
    have hG (t : ℝ) (ht : t ∈ Ioo 0 T) :
        HasDerivAt G (Real.exp (D * t) * (D * (r t)^2 + 2 * r t * u t)) t := by
      have hl : HasDerivAt (fun x : ℝ => D * x) D t := by
        simpa using (hasDerivAt_id t).const_mul D
      have he := (Real.hasDerivAt_exp (D * t)).comp t hl
      convert he.mul (hsq t ht) using 1 <;>
        (try dsimp only [G, Function.comp_apply, Pi.mul_apply]) <;> ring
    have hm : MonotoneOn G (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcG.continuousOn
      · intro t ht
        rw [interior_Icc] at ht
        exact (hG t ht).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        rw [(hG t ht).deriv]
        apply mul_nonneg (Real.exp_pos _).le
        have hR' : (r t)^2 ≤ R := by
          simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] using
            hR t ⟨ht.1.le, ht.2.le⟩
        have hh := mul_le_mul_of_nonneg_left hR' (mul_nonneg hK (sq_nonneg (r t)))
        have hl := (abs_le.mp (hspeed t ht)).1
        dsimp only [D]
        nlinarith only [hh, hl, hneg]
    have hbad : (r 0)^2 ≤ 0 := by
      simpa [G, hrT] using
        hm (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT.le⟩)
          (show T ∈ Icc 0 T from ⟨hT.le, le_rfl⟩) hT.le
    exact (not_lt_of_ge hbad) (pow_pos hr0 2)
  refine ⟨λ₀, hpos, ?_, K, hK, hspeed, ?_⟩
  · intro z y hy
    let N := B z + K * |ω z y|
    have hc : IsClosed {t : ℝ | |J z y - λ₀ * ω z y| ≤ N * (r t)^4} :=
      isClosed_le continuous_const (continuous_const.mul (hr.pow 4))
    have hi : Ioo 0 T ⊆ {t : ℝ | |J z y - λ₀ * ω z y| ≤ N * (r t)^4} := by
      intro t ht
      change |J z y - λ₀ * ω z y| ≤ N * (r t)^4
      let v := 2 * r t * u t
      calc
        _ = |(v * ω z y + J z y) - (v + λ₀) * ω z y| := by congr 1 <;> ring
        _ ≤ |v * ω z y + J z y| + |(v + λ₀) * ω z y| := by
          simpa only [Real.norm_eq_abs] using
            norm_sub_le (v * ω z y + J z y) ((v + λ₀) * ω z y)
        _ ≤ B z * (r t)^4 + (K * (r t)^4) * |ω z y| := by
          rw [abs_mul (v + λ₀)]
          exact add_le_add (hraw t ht z y hy)
            (mul_le_mul_of_nonneg_right (hspeed t ht) (abs_nonneg _))
        _ = _ := by dsimp only [N]; ring
    have hTc : T ∈ closure (Ioo (0 : ℝ) T) := by
      rw [closure_Ioo hT.ne]
      exact ⟨hT.le, le_rfl⟩
    have h := closure_minimal hi hc hTc
    change |J z y - λ₀ * ω z y| ≤ N * (r T)^4 at h
    have hz : |J z y - λ₀ * ω z y| = 0 :=
      le_antisymm (by simpa [hrT] using h) (abs_nonneg _)
    exact sub_eq_zero.mp (abs_eq_zero.mp hz)
  · intro t ht
    have hdiff : DifferentiableOn ℝ (fun s => (r s)^2) (Ioo t T) :=
      fun s hs => (hsq s ⟨ht.1.trans_lt hs.1, hs.2⟩).differentiableAt.differentiableWithinAt
    obtain ⟨s, hs, he⟩ :=
      exists_deriv_eq_slope (fun x => (r x)^2) ht.2 hr2.continuousOn hdiff
    have hs' : s ∈ Ioo 0 T := ⟨ht.1.trans_lt hs.1, hs.2⟩
    rw [(hsq s hs').deriv] at he
    have he' : 2 * r s * u s = -((r t)^2 / (T - t)) := by
      simpa [hrT, neg_div] using he
    refine ⟨s, hs, ?_⟩
    calc
      _ = |-(2 * r s * u s + λ₀)| := by rw [he']; congr 1 <;> ring
      _ = _ := abs_neg _
      _ ≤ _ := hspeed s hs'



end Problem
