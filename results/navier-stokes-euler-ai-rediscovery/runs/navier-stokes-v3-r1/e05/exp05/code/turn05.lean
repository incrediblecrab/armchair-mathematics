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
open scoped RealInnerProductSpace

namespace PressureFree

abbrev X := EuclideanSpace ℝ (Fin 3)

noncomputable def N (a : X → X) : ℝ := Real.sqrt (∫ x, ‖a x‖ ^ 2)

theorem product_bound {a b : X → X} (ha : MemLp a 2) (hb : MemLp b 2) :
    (∫ x, ‖a x‖ * ‖b x‖) ≤ N a * N b := by
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (f := a) (g := b) (by simpa using ha) (by simpa using hb)
  simpa [N, Real.sqrt_eq_rpow, Real.rpow_ofNat, one_div] using h

noncomputable def stress (a b : X → X) (A : X → X →L[ℝ] X) (x : X) : ℝ :=
  ⟪a x, A x (a x)⟫_ℝ - ⟪b x, A x (b x)⟫_ℝ

theorem stress_pointwise (a b : X) (A : X →L[ℝ] X) :
    |⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ| ≤ ‖A‖ * ((‖a‖ + ‖b‖) * ‖a - b‖) := by
  have he : ⟪a, A a⟫_ℝ - ⟪b, A b⟫_ℝ =
      ⟪a, A (a - b)⟫_ℝ + ⟪a - b, A b⟫_ℝ := by
    rw [map_sub, inner_sub_right, inner_sub_left]
    ring
  rw [he]
  calc
    _ ≤ |⟪a, A (a - b)⟫_ℝ| + |⟪a - b, A b⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖a‖ * ‖A (a - b)‖ + ‖a - b‖ * ‖A b‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖a‖ * (‖A‖ * ‖a - b‖) + ‖a - b‖ * (‖A‖ * ‖b‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _))
    _ = _ := by ring

theorem stress_test_bound {a b : X → X} (ha : MemLp a 2) (hb : MemLp b 2)
    (A : X → X →L[ℝ] X) {L : ℝ} (hL : 0 ≤ L) (hA : ∀ x, ‖A x‖ ≤ L) :
    (∫ x, |stress a b A x|) ≤ L * ((N a + N b) * N (a - b)) := by
  let z := a - b
  have hz : MemLp z 2 := ha.sub hb
  have haz : Integrable (fun x => ‖a x‖ * ‖z x‖) := ha.norm.integrable_mul hz.norm
  have hbz : Integrable (fun x => ‖b x‖ * ‖z x‖) := hb.norm.integrable_mul hz.norm
  have hi : Integrable (fun x => (‖a x‖ + ‖b x‖) * ‖z x‖) :=
    (ha.norm.add hb.norm).integrable_mul hz.norm
  have hmaj (x : X) : |stress a b A x| ≤ L * ((‖a x‖ + ‖b x‖) * ‖z x‖) :=
    (stress_pointwise _ _ _).trans (mul_le_mul_of_nonneg_right (hA x) (by positivity))
  calc
    _ ≤ ∫ x, L * ((‖a x‖ + ‖b x‖) * ‖z x‖) :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hi.const_mul L) (Eventually.of_forall hmaj)
    _ = L * ((∫ x, ‖a x‖ * ‖z x‖) + ∫ x, ‖b x‖ * ‖z x‖) := by
      simp_rw [integral_const_mul, add_mul]
      rw [integral_add haz hbz]
    _ ≤ L * (N a * N z + N b * N z) := mul_le_mul_of_nonneg_left
      (add_le_add (product_bound ha hz) (product_bound hb hz)) hL
    _ = _ := by rw [← add_mul]

theorem integrated_stress_test {v w : ℝ → X → X} {t M L : ℝ}
    (ht : 0 ≤ t) (hL : 0 ≤ L) (A : ℝ → X → X →L[ℝ] X)
    (hs : ∀ r ∈ Ioc 0 t, MemLp (v r) 2 ∧ MemLp (w r) 2 ∧ N (v r) + N (w r) ≤ M)
    (hA : ∀ r ∈ Ioc 0 t, ∀ x, ‖A r x‖ ≤ L)
    (hi : IntervalIntegrable (fun r => N (v r - w r)) volume 0 t) :
    |∫ r in (0 : ℝ)..t, ∫ x, stress (v r) (w r) (A r) x| ≤
      L * M * ∫ r in (0 : ℝ)..t, N (v r - w r) := by
  simp only [intervalIntegral.integral_of_le ht]
  calc
    _ ≤ ∫ r in Ioc 0 t, |∫ x, stress (v r) (w r) (A r) x| := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := volume.restrict (Ioc 0 t))
          (fun r => ∫ x, stress (v r) (w r) (A r) x))
    _ ≤ ∫ r in Ioc 0 t, L * M * N (v r - w r) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
        (hi.1.const_mul (L*M))
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
      obtain ⟨hv, hw, hM⟩ := hs r hr
      calc
        _ ≤ ∫ x, |stress (v r) (w r) (A r) x| := by
          simpa only [Real.norm_eq_abs] using
            (norm_integral_le_integral_norm (stress (v r) (w r) (A r)))
        _ ≤ _ := stress_test_bound hv hw (A r) hL (hA r hr)
        _ ≤ L * M * N (v r - w r) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hM (Real.sqrt_nonneg _)) hL
    _ = _ := integral_const_mul _ _

theorem fixed_cutoff_volterra {T K M θ : ℝ} {g low : ℝ → ℝ}
    (hT : 0 ≤ T) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hg : ∀ t ∈ Icc 0 T, 0 ≤ g t ∧ g t ≤ M)
    (hi : ∀ t ∈ Icc 0 T, IntervalIntegrable g volume 0 t)
    (hcapture : ∀ t ∈ Icc 0 T, θ * g t ≤ low t)
    (hlow : ∀ t ∈ Icc 0 T, low t ≤ K * ∫ r in (0 : ℝ)..t, g r) :
    ∀ t ∈ Icc 0 T, g t = 0 := by
  let k := K / θ + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hkθ : K < θ * k := by dsimp [k]; field_simp <;> linarith
  let S := (fun t => g t / Real.exp (k*t)) '' Icc 0 T
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hs : S.Nonempty := ⟨_, mem_image_of_mem _ hzero⟩
  have hbd : BddAbove S := by
    refine ⟨M, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    have hex : 1 ≤ Real.exp (k*r) := Real.one_le_exp (mul_nonneg hk.le hr.1)
    exact (div_le_self (hg r hr).1 hex).trans (hg r hr).2
  let B := sSup S
  have hsup (r : ℝ) (hr : r ∈ Icc 0 T) : g r / Real.exp (k*r) ≤ B :=
    le_csSup hbd (mem_image_of_mem _ hr)
  have hB : 0 ≤ B := (div_nonneg (hg 0 hzero).1 (Real.exp_pos _).le).trans (hsup 0 hzero)
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) :
      g t / Real.exp (k*t) ≤ K * B / (θ*k) := by
    have hcont : Continuous (fun r : ℝ => B * Real.exp (k*r)) := by fun_prop
    have hcomp := intervalIntegral.integral_mono_on ht.1 (hi t ht)
      (hcont.intervalIntegrable 0 t) (fun r hr =>
        (div_le_iff₀ (Real.exp_pos _)).1 (hsup r ⟨hr.1, hr.2.trans ht.2⟩))
    have hder (r : ℝ) : HasDerivAt (fun s : ℝ => B * Real.exp (k*s) / k)
        (B * Real.exp (k*r)) r := by
      have h := ((((hasDerivAt_id r).const_mul k).exp).const_mul B).div_const k
      convert h using 1 <;> first | rfl | (dsimp <;> field_simp [hk.ne'] <;> ring)
    have hprim := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := 0) (b := t) (fun r _ => hder r) (hcont.intervalIntegrable 0 t)
    rw [hprim] at hcomp
    simp only [mul_zero, Real.exp_zero, mul_one] at hcomp
    have hmain := (hcapture t ht).trans ((hlow t ht).trans (mul_le_mul_of_nonneg_left hcomp hK))
    have hmain' : θ * g t ≤ K * (B * Real.exp (k*t) / k) :=
      hmain.trans (mul_le_mul_of_nonneg_left (sub_le_self _ (div_nonneg hB hk.le)) hK)
    rw [div_le_iff₀ (Real.exp_pos _)]
    calc
      g t ≤ (K * (B * Real.exp (k*t) / k)) / θ := (le_div_iff₀ hθ).2 (by linarith)
      _ = K * B / (θ*k) * Real.exp (k*t) := by field_simp [hθ.ne', hk.ne'] <;> ring
  have hself : B ≤ K * B / (θ*k) := by
    apply csSup_le hs
    rintro _ ⟨r, hr, rfl⟩
    exact hbound r hr
  have hvan : B = 0 := by
    by_contra hn
    have hpos := lt_of_le_of_ne hB (Ne.symm hn)
    have hlt := mul_lt_mul_of_pos_right hkθ hpos
    have hh := (le_div_iff₀ (mul_pos hθ hk)).1 hself
    nlinarith
  intro t ht
  have h := (div_le_iff₀ (Real.exp_pos _)).1 (hsup t ht)
  rw [hvan, zero_mul] at h
  exact le_antisymm h (hg t ht).1

end PressureFree



end Problem
