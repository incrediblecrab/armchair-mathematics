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

open Set MeasureTheory InnerProductSpace Filter
open scoped RealInnerProductSpace Laplacian Interval Topology

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

set_option maxHeartbeats 2400000 in
theorem frozen_profile_all_loop_balances
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    {U : V₃ → V₃} (hU : ContDiff ℝ 1 U) (ν : ℝ)
    (r k t : ℕ → ℝ) (b c : ℕ → V₃) (q : ℕ → V₃ → ℝ)
    (hr : ∀ n, 0 ≤ r n) (hlim : Tendsto r atTop (𝓝 0))
    (ht : ∀ n, 0 ≤ t n) (hq : ∀ n, ContDiff ℝ 1 (q n))
    (hbal : ∀ n y, k n • U y + fderiv ℝ U y (k n • y + U y + b n) =
      ν • Δ U y - gradient (q n) y + r n ^ 3 • f (c n + r n • y) (t n)) :
    ∃ (a : ℝ) (d : V₃), ∀ γ : ℝ → V₃, ContDiff ℝ 1 γ → γ 1 = γ 0 →
      (∫ s in (0 : ℝ)..1,
        ⟪ν • Δ U (γ s) - fderiv ℝ U (γ s) (U (γ s)), deriv γ s⟫_ℝ) =
      ∫ s in (0 : ℝ)..1,
        ⟪a • U (γ s) + fderiv ℝ U (γ s) (a • γ s + d), deriv γ s⟫_ℝ := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hbound (x : V₃) (s : ℝ) (hs : 0 ≤ s) : ‖f x s‖ ≤ C := by
    have h : ‖(↿f) (x, s)‖ ≤ C := by simpa using hC x s hs
    change ‖f x s‖ ≤ C at h
    exact h
  have hslice (s : ℝ) (hs : 0 ≤ s) : Continuous (fun x : V₃ => f x s) := by
    have hm : MapsTo (fun x : V₃ => (x, s)) univ (univ ×ˢ Ici 0) :=
      fun x _ => ⟨mem_univ x, hs⟩
    exact continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)
  let Loop := {γ : ℝ → V₃ // ContDiff ℝ 1 γ ∧ γ 1 = γ 0}
  let D := fun y : V₃ => fderiv ℝ U y
  let B (a : ℝ × V₃) (y : V₃) := a.1 • U y + D y (a.1 • y + a.2)
  have hD : Continuous D := hU.continuous_fderiv (by norm_num)
  have hB (a : ℝ × V₃) : Continuous (B a) := by
    dsimp only [B]
    first
    | exact (hU.continuous.const_smul a.1).add
        (hD.clm_apply ((continuous_id.const_smul a.1).add continuous_const))
    | fun_prop
  have hBa (a b' : ℝ × V₃) (y : V₃) : B (a + b') y = B a y + B b' y := by
    change (a.1 + b'.1) • U y + D y ((a.1 + b'.1) • y + (a.2 + b'.2)) =
      (a.1 • U y + D y (a.1 • y + a.2)) + (b'.1 • U y + D y (b'.1 • y + b'.2))
    simp only [add_smul, map_add]
    abel
  have hBs (z : ℝ) (a : ℝ × V₃) (y : V₃) : B (z • a) y = z • B a y := by
    change (z * a.1) • U y + D y ((z * a.1) • y + z • a.2) =
      z • (a.1 • U y + D y (a.1 • y + a.2))
    simp only [← smul_smul, map_add, map_smul, smul_add]
  let J (a : ℝ × V₃) (g : Loop) (s : ℝ) := ⟪B a (g.val s), deriv g.val s⟫_ℝ
  have hdg (g : Loop) : Continuous (deriv g.val) :=
    g.property.1.continuous_deriv (by norm_num)
  have hJ (a : ℝ × V₃) (g : Loop) : Continuous (J a g) :=
    ((hB a).comp g.property.1.continuous).inner (hdg g)
  let L : (ℝ × V₃) →ₗ[ℝ] (Loop → ℝ) :=
    { toFun := fun a g => ∫ s in (0 : ℝ)..1, J a g s
      map_add' := by
        intro a b'
        funext g
        change (∫ s in (0 : ℝ)..1, J (a + b') g s) =
          (∫ s in (0 : ℝ)..1, J a g s) + ∫ s in (0 : ℝ)..1, J b' g s
        rw [← intervalIntegral.integral_add ((hJ a g).intervalIntegrable 0 1)
          ((hJ b' g).intervalIntegrable 0 1)]
        apply intervalIntegral.integral_congr
        intro s _
        simp only [J, hBa, inner_add_left]
      map_smul' := by
        intro z a
        funext g
        change (∫ s in (0 : ℝ)..1, J (z • a) g s) =
          z * ∫ s in (0 : ℝ)..1, J a g s
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro s _
        simp only [J, hBs, real_inner_smul_left] }
  let T (g : Loop) := ∫ s in (0 : ℝ)..1,
    ⟪ν • Δ U (g.val s) - D (g.val s) (U (g.val s)), deriv g.val s⟫_ℝ
  have hLT : Tendsto (fun n => L (k n, b n)) atTop (𝓝 T) := by
    apply tendsto_pi_nhds.mpr
    intro g
    let G (n : ℕ) (s : ℝ) :=
      ⟪r n ^ 3 • f (c n + r n • g.val s) (t n), deriv g.val s⟫_ℝ
    have hG (n : ℕ) : Continuous (G n) := by
      have hpath : Continuous (fun s : ℝ => c n + r n • g.val s) :=
        continuous_const.add (g.property.1.continuous.const_smul (r n))
      have hc : Continuous (fun s : ℝ => f (c n + r n • g.val s) (t n)) :=
        (hslice (t n) (ht n)).comp hpath
      exact (hc.const_smul (r n ^ 3)).inner (hdg g)
    let Q (n : ℕ) := (q n) ∘ g.val
    have hQ (n : ℕ) : ContDiff ℝ 1 (Q n) := (hq n).comp g.property.1
    have hdQ (n : ℕ) : Continuous (deriv (Q n)) := (hQ n).continuous_deriv (by norm_num)
    have hgrad (n : ℕ) (s : ℝ) :
        deriv (Q n) s = ⟪gradient (q n) (g.val s), deriv g.val s⟫_ℝ := by
      have hp := ((hq n).differentiable (by norm_num) (g.val s)).hasFDerivAt.comp_hasDerivAt s
        ((g.property.1.differentiable (by norm_num) s).hasDerivAt)
      calc
        deriv (Q n) s = fderiv ℝ (q n) (g.val s) (deriv g.val s) := hp.deriv
        _ = _ := by
          change (fderiv ℝ (q n) (g.val s)) (deriv g.val s) =
            ((toDual ℝ V₃) ((toDual ℝ V₃).symm (fderiv ℝ (q n) (g.val s)))) (deriv g.val s)
          simp
    have hQzero (n : ℕ) : (∫ s in (0 : ℝ)..1, deriv (Q n) s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => ((hQ n).differentiable (by norm_num) s).hasDerivAt)
        ((hdQ n).intervalIntegrable 0 1)]
      simp only [Q, Function.comp_apply, g.property.2, sub_self]
    have hrel (n : ℕ) : L (k n, b n) g = T g + ∫ s in (0 : ℝ)..1, G n s := by
      have hp : T g = ∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s - G n s := by
        unfold T
        apply intervalIntegral.integral_congr
        intro s _
        change ⟪ν • Δ U (g.val s) - D (g.val s) (U (g.val s)), deriv g.val s⟫_ℝ =
          J (k n, b n) g s + deriv (Q n) s - G n s
        rw [hgrad n s]
        have hb := congrArg (fun z : V₃ => ⟪z, deriv g.val s⟫_ℝ) (hbal n (g.val s))
        simp only [J, B, D, G, map_add, inner_add_left, inner_sub_left] at hb ⊢
        linarith only [hb]
      have hsum : Continuous (fun s : ℝ => J (k n, b n) g s + deriv (Q n) s) :=
        (hJ (k n, b n) g).add (hdQ n)
      have hsub :
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s - G n s) =
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s) -
          (∫ s in (0 : ℝ)..1, G n s) :=
        intervalIntegral.integral_sub (hsum.intervalIntegrable 0 1)
          ((hG n).intervalIntegrable 0 1)
      have hadd :
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s + deriv (Q n) s) =
          (∫ s in (0 : ℝ)..1, J (k n, b n) g s) +
          (∫ s in (0 : ℝ)..1, deriv (Q n) s) :=
        intervalIntegral.integral_add ((hJ (k n, b n) g).intervalIntegrable 0 1)
          ((hdQ n).intervalIntegrable 0 1)
      rw [hsub, hadd, hQzero n, add_zero] at hp
      change (∫ s in (0 : ℝ)..1, J (k n, b n) g s) = _
      linarith only [hp]
    have hGb (n : ℕ) : ‖∫ s in (0 : ℝ)..1, G n s‖ ≤
        r n ^ 3 * C * ∫ s in (0 : ℝ)..1, ‖deriv g.val s‖ := by
      calc
        _ ≤ ∫ s in (0 : ℝ)..1, ‖G n s‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)
        _ ≤ ∫ s in (0 : ℝ)..1, r n ^ 3 * C * ‖deriv g.val s‖ := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            ((hG n).norm.intervalIntegrable 0 1)
            ((continuous_const.mul (hdg g).norm).intervalIntegrable 0 1)
          intro s _
          calc
            ‖G n s‖ ≤ ‖r n ^ 3 • f (c n + r n • g.val s) (t n)‖ * ‖deriv g.val s‖ := by
              simpa only [G, Real.norm_eq_abs] using
                abs_real_inner_le_norm (r n ^ 3 • f (c n + r n • g.val s) (t n)) (deriv g.val s)
            _ ≤ _ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hr n) 3)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hbound _ _ (ht n)) (pow_nonneg (hr n) 3))
                (norm_nonneg _)
        _ = _ := by rw [intervalIntegral.integral_const_mul]
    have hsmall : Tendsto (fun n => ∫ s in (0 : ℝ)..1, G n s) atTop (𝓝 0) := by
      apply squeeze_zero_norm hGb
      simpa using (((hlim.pow 3).mul_const C).mul_const
        (∫ s in (0 : ℝ)..1, ‖deriv g.val s‖))
    change Tendsto (fun n => L (k n, b n) g) atTop (𝓝 (T g))
    simp_rw [hrel]
    simpa only [add_zero] using
      (show Tendsto (fun _ : ℕ => T g) atTop (𝓝 (T g)) from tendsto_const_nhds).add hsmall
  letI : FiniteDimensional ℝ L.range := by
    first
    | infer_instance
    | exact FiniteDimensional.of_surjective L.rangeRestrict L.rangeRestrict_surjective
  have hmem : T ∈ L.range := L.range.isClosed_of_finiteDimensional.mem_of_tendsto hLT
    (Eventually.of_forall fun n => ⟨(k n, b n), rfl⟩)
  obtain ⟨⟨a, d⟩, had⟩ := hmem
  exact ⟨a, d, fun γ hγ hc => (congrFun had (⟨γ, hγ, hc⟩ : Loop)).symm⟩



end Problem
