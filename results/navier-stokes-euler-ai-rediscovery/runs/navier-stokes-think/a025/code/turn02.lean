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

open Filter Set MeasureTheory
open scoped Topology InnerProductSpace

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

theorem shrinking_profile_joint_loop_constraint
    {k : ℕ} {X : V₃ → V₃} {B : Fin k → V₃ → V₃}
    (hX : Continuous X) (hB : ∀ j, Continuous (B j))
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    {r t : ℕ → ℝ} {a : ℕ → V₃} {c : ℕ → Fin k → ℝ}
    {p : ℕ → V₃ → ℝ}
    (hr : Tendsto r atTop (𝓝 0)) (ht : ∀ n, 0 ≤ t n)
    (hp : ∀ n, Differentiable ℝ (p n))
    (hbal : ∀ n y d, inner ℝ (X y) d =
      (∑ j, c n j * inner ℝ (B j y) d) + fderiv ℝ (p n) y d +
        (r n)^3 * inner ℝ (f (a n + r n • y) (t n)) d) :
    ∃ b : Fin k → ℝ, ∀ γ w : ℝ → V₃, Continuous w →
      (∀ s, HasDerivAt γ (w s) s) → γ 0 = γ 1 →
      (∫ s in (0 : ℝ)..1, inner ℝ (X (γ s)) (w s)) =
        ∑ j, b j * ∫ s in (0 : ℝ)..1, inner ℝ (B j (γ s)) (w s) := by
  classical
  obtain ⟨K, hK⟩ := hf.decay 0 0
  have hforce (y : V₃) (n : ℕ) : ‖f y (t n)‖ ≤ K := by
    have H : ‖(↿f) (y, t n)‖ ≤ K := by simpa using hK y (t n) (ht n)
    change ‖f y (t n)‖ ≤ K at H
    exact H
  have hK₀ : 0 ≤ K := (norm_nonneg _).trans (hforce 0 0)
  let Loop := {z : (ℝ → V₃) × (ℝ → V₃) //
    Continuous z.2 ∧ (∀ s, HasDerivAt z.1 (z.2 s) s) ∧ z.1 0 = z.1 1}
  let W (Y : V₃ → V₃) (z : Loop) : ℝ :=
    ∫ s in (0 : ℝ)..1, inner ℝ (Y (z.val.1 s)) (z.val.2 s)
  let L : (Fin k → ℝ) →ₗ[ℝ] (Loop → ℝ) :=
    { toFun := fun b z => ∑ j, b j * W (B j) z
      map_add' := by
        intro b d
        funext z
        simp [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro u b
        funext z
        simp [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc] }
  have hlim : Tendsto (fun n => L (c n)) atTop (𝓝 (W X)) := by
    apply tendsto_pi_nhds.mpr
    intro z
    let γ := z.val.1
    let w := z.val.2
    have hw : Continuous w := z.property.1
    have hγd (s : ℝ) : HasDerivAt γ (w s) s := z.property.2.1 s
    have hγ : Continuous γ :=
      continuous_iff_continuousAt.mpr fun s => (hγd s).continuousAt
    have hend : γ 0 = γ 1 := z.property.2.2
    let U (s : ℝ) := inner ℝ (X (γ s)) (w s)
    let D (j : Fin k) (s : ℝ) := inner ℝ (B j (γ s)) (w s)
    let F (n : ℕ) (s : ℝ) := inner ℝ (f (a n + r n • γ s) (t n)) (w s)
    have hU : Continuous U := by dsimp only [U]; fun_prop
    have hD (j : Fin k) : Continuous (D j) := by dsimp only [D]; fun_prop
    have hF (n : ℕ) : Continuous (F n) := by
      have hm : MapsTo (fun x : V₃ => (x, t n)) univ (univ ×ˢ Ici 0) :=
        fun x _ => ⟨mem_univ x, ht n⟩
      have hs : Continuous (fun x => f x (t n)) :=
        continuousOn_univ.mp (hf.smooth.continuousOn.comp (by fun_prop) hm)
      have ha : Continuous (fun s => a n + r n • γ s) := by fun_prop
      exact (hs.comp ha).inner hw
    let S (n : ℕ) (s : ℝ) := ∑ j, c n j * D j s
    have hS (n : ℕ) : Continuous (S n) := by dsimp only [S]; fun_prop
    let G (n : ℕ) (s : ℝ) := U s - S n s - (r n)^3 * F n s
    have hG (n : ℕ) : Continuous (G n) :=
      (hU.sub (hS n)).sub (continuous_const.mul (hF n))
    have hder (n : ℕ) (s : ℝ) :
        HasDerivAt (fun u => p n (γ u)) (G n s) s := by
      have he : G n s = fderiv ℝ (p n) (γ s) (w s) := by
        dsimp only [G, U, S, D, F]
        linarith only [hbal n (γ s) (w s)]
      rw [he]
      exact ((hp n (γ s)).hasFDerivAt).comp_hasDerivAt s (hγd s)
    have hzero (n : ℕ) : (∫ s in (0 : ℝ)..1, G n s) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s _ => hder n s) ((hG n).intervalIntegrable _ _), hend, sub_self]
    have hsum (n : ℕ) : (∫ s in (0 : ℝ)..1, S n s) =
        ∑ j, c n j * W (B j) z := by
      change (∫ s in (0 : ℝ)..1, ∑ j, c n j * D j s) =
        ∑ j, c n j * ∫ s in (0 : ℝ)..1, D j s
      have aux (J : Finset (Fin k)) :
          (∫ s in (0 : ℝ)..1, ∑ j ∈ J, c n j * D j s) =
            ∑ j ∈ J, c n j * ∫ s in (0 : ℝ)..1, D j s := by
        induction J using Finset.induction_on with
        | empty => simp
        | @insert j J hj ih =>
          simp only [Finset.sum_insert hj]
          have hcj : Continuous (fun s : ℝ => c n j * D j s) :=
            continuous_const.mul (hD j)
          have hcJ : Continuous (fun s => ∑ i ∈ J, c n i * D i s) := by fun_prop
          have hij : IntervalIntegrable (fun s => c n j * D j s) volume 0 1 :=
            hcj.intervalIntegrable _ _
          have hiJ : IntervalIntegrable (fun s => ∑ i ∈ J, c n i * D i s) volume 0 1 :=
            hcJ.intervalIntegrable _ _
          rw [intervalIntegral.integral_add hij hiJ, intervalIntegral.integral_const_mul, ih]
      exact aux Finset.univ
    have hwork (n : ℕ) : L (c n) z =
        W X z - (r n)^3 * ∫ s in (0 : ℝ)..1, F n s := by
      have hUS : IntervalIntegrable (fun s => U s - S n s) volume 0 1 :=
        (hU.sub (hS n)).intervalIntegrable _ _
      have hCF : Continuous (fun s => (r n)^3 * F n s) :=
        continuous_const.mul (hF n)
      have hiF : IntervalIntegrable (fun s => (r n)^3 * F n s) volume 0 1 :=
        hCF.intervalIntegrable _ _
      have hiU : IntervalIntegrable U volume 0 1 := hU.intervalIntegrable _ _
      have hiS : IntervalIntegrable (S n) volume 0 1 := (hS n).intervalIntegrable _ _
      have hh := hzero n
      dsimp only [G] at hh
      rw [intervalIntegral.integral_sub hUS hiF, intervalIntegral.integral_sub hiU hiS,
        hsum n, intervalIntegral.integral_const_mul] at hh
      change (∑ j, c n j * W (B j) z) =
        (∫ s in (0 : ℝ)..1, U s) - (r n)^3 * ∫ s in (0 : ℝ)..1, F n s
      linarith only [hh]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)
      ).exists_bound_of_continuousOn hw.continuousOn
    have hbound (n : ℕ) : ‖∫ s in (0 : ℝ)..1, F n s‖ ≤ K * M := by
      have hb (s : ℝ) (hs : s ∈ uIoc (0 : ℝ) 1) : ‖F n s‖ ≤ K * M := by
        rw [uIoc_of_le zero_le_one] at hs
        exact (norm_inner_le_norm _ _).trans
          (mul_le_mul (hforce _ n) (hM s ⟨hs.1.le, hs.2⟩) (norm_nonneg _) hK₀)
      simpa using intervalIntegral.norm_integral_le_of_norm_le_const hb
    have herr : Tendsto (fun n => (r n)^3 * ∫ s in (0 : ℝ)..1, F n s)
        atTop (𝓝 0) := by
      apply squeeze_zero_norm (fun n => (norm_mul _ _).le.trans
        (mul_le_mul_of_nonneg_left (hbound n) (norm_nonneg ((r n)^3))))
      simpa using (hr.pow 3).norm.mul_const (K * M)
    simpa only [hwork, sub_zero] using
      (tendsto_const_nhds (x := W X z)).sub herr
  have hclosed : IsClosed (Set.range L) := L.range.isClosed_of_finiteDimensional
  obtain ⟨b, hb⟩ := hclosed.mem_of_tendsto hlim
    (Eventually.of_forall fun n => ⟨c n, rfl⟩)
  refine ⟨b, fun γ w hw hγ he => ?_⟩
  exact (congrFun hb (⟨(γ, w), hw, hγ, he⟩ : Loop)).symm



end Problem
