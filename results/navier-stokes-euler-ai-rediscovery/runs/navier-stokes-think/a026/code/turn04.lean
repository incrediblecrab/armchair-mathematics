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

open ContDiff Set InnerProductSpace
open scoped Laplacian RealInnerProductSpace BigOperators

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private theorem energy_diff_fderiv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : V₃ → F) (hg : ContDiff ℝ ∞ g) : Differentiable ℝ (fderiv ℝ g) := by
  have h₂ : ContDiff ℝ (1 + 1) g := hg.of_le (by norm_num)
  have h₁ : ContDiff ℝ 1 (fderiv ℝ g) := by
    first
    | exact hg.fderiv_right (by norm_num)
    | exact (contDiff_succ_iff_fderiv.mp h₂).2.2
    | exact (contDiff_succ_iff_fderiv.mp h₂).2
    | have h := (contDiff_succ_iff_fderiv (by simp)).mp h₂
      tauto
    | exact ((contDiff_infty_iff_fderiv.mp hg).2).of_le (by norm_num)
    | exact?
  exact h₁.differentiable (by norm_num)

private theorem energy_diag_eq {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : V₃ → F) (hg : ContDiff ℝ ∞ g) (x e : V₃) :
    iteratedFDeriv ℝ 2 g x (fun _ => e) =
      fderiv ℝ (fun y => fderiv ℝ g y e) x e := by
  let L : (V₃ →L[ℝ] F) →L[ℝ] F := ContinuousLinearMap.apply ℝ F e
  have hL : HasFDerivAt (fun y => fderiv ℝ g y e)
      (L.comp (fderiv ℝ (fderiv ℝ g) x)) x :=
    L.hasFDerivAt.comp x (energy_diff_fderiv g hg x).hasFDerivAt
  rw [hL.fderiv]
  change iteratedFDeriv ℝ 2 g x (fun _ => e) = fderiv ℝ (fderiv ℝ g) x e e
  first | rw [iteratedFDeriv_two_apply] | rfl | exact?

theorem relative_energy_hessian_diagonal
    (d : V₃ → V₃) (hd : ContDiff ℝ ∞ d) (x e : V₃) :
    iteratedFDeriv ℝ 2 (fun y => ⟪d y, d y⟫_ℝ) x (fun _ => e) =
      2 * ⟪iteratedFDeriv ℝ 2 d x (fun _ => e), d x⟫_ℝ +
        2 * ‖fderiv ℝ d x e‖ ^ 2 := by
  let k : V₃ → ℝ := fun y => ⟪d y, d y⟫_ℝ
  let A : V₃ → V₃ := fun y => fderiv ℝ d y e
  have hk : ContDiff ℝ ∞ k := hd.inner ℝ hd
  have hd' := hd.differentiable (by norm_num)
  have hA : DifferentiableAt ℝ A x :=
    (energy_diff_fderiv d hd x).clm_apply differentiableAt_const
  have hfirst (y : V₃) :
      fderiv ℝ k y e = ⟪A y, d y⟫_ℝ + ⟪A y, d y⟫_ℝ := by
    change fderiv ℝ (fun z => ⟪d z, d z⟫_ℝ) y e = _
    rw [((hd' y).hasFDerivAt.inner ℝ (hd' y).hasFDerivAt).fderiv]
    change ⟪d y, A y⟫_ℝ + ⟪A y, d y⟫_ℝ = _
    rw [real_inner_comm (d y) (A y)]
  have hi := hA.hasFDerivAt.inner ℝ (hd' x).hasFDerivAt
  have hdouble : HasFDerivAt
      (fun y => ⟪A y, d y⟫_ℝ + ⟪A y, d y⟫_ℝ) _ x := hi.add hi
  change iteratedFDeriv ℝ 2 k x (fun _ => e) = _
  rw [energy_diag_eq k hk, energy_diag_eq d hd, funext hfirst, hdouble.fderiv]
  change (⟪A x, A x⟫_ℝ + ⟪fderiv ℝ A x e, d x⟫_ℝ) +
      (⟪A x, A x⟫_ℝ + ⟪fderiv ℝ A x e, d x⟫_ℝ) =
    2 * ⟪fderiv ℝ A x e, d x⟫_ℝ + 2 * ‖A x‖ ^ 2
  rw [real_inner_self_eq_norm_sq]
  ring

set_option maxHeartbeats 4000000 in
theorem laplacian_relative_energy_density
    (d : V₃ → V₃) (hd : ContDiff ℝ ∞ d)
    (b : OrthonormalBasis (Fin 3) ℝ V₃) (x : V₃) :
    Δ (fun y => ⟪d y, d y⟫_ℝ) x =
      2 * ⟪Δ d x, d x⟫_ℝ + 2 * ∑ i, ‖fderiv ℝ d x (b i)‖ ^ 2 := by
  classical
  have tuple_eq (e : V₃) : (![e, e] : Fin 2 → V₃) = (fun _ => e) := by
    funext j
    fin_cases j <;> rfl
  have lap {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [FiniteDimensional ℝ F] [CompleteSpace F] (g : V₃ → F) (hg : ContDiff ℝ ∞ g) :
      Δ g x = ∑ i, iteratedFDeriv ℝ 2 g x (fun _ => b i) := by
    have hg₂ : ContDiff ℝ 2 g := hg.of_le (by norm_num)
    have hx₂ : ContDiffAt ℝ 2 g x := hg₂.contDiffAt
    first
    | rw [laplacian_eq_iteratedFDeriv_orthonormalBasis b]
    | rw [laplacian_eq_iteratedFDeriv_orthonormalBasis g b]
    | rw [laplacian_eq_iteratedFDeriv_orthonormalBasis b g]
    | rw [laplacian_eq_sum_orthonormalBasis b]
    | rw [laplacian_eq_sum_orthonormalBasis g b]
    | rw [laplacian_eq_sum b]
    | rw [laplacian_eq_sum g b]
    | rw [b.laplacian_eq_sum]
    | have h : Δ g = ∑ i, (fun y => iteratedFDeriv ℝ 2 g y ![b i, b i]) := by exact?
      simpa only [Finset.sum_apply, tuple_eq] using congrFun h x
    | have h : Δ g = fun y => ∑ i, iteratedFDeriv ℝ 2 g y ![b i, b i] := by exact?
      simpa only [tuple_eq] using congrFun h x
    | have h : Δ g = ∑ i, (fun y => iteratedFDeriv ℝ 2 g y (fun _ => b i)) := by exact?
      simpa only [Finset.sum_apply] using congrFun h x
    | have h : Δ g = fun y => ∑ i, iteratedFDeriv ℝ 2 g y (fun _ => b i) := by exact?
      exact congrFun h x
    | have h : Δ g x = ∑ i, fderiv ℝ (fun y => fderiv ℝ g y (b i)) x (b i) := by
        exact?
      simpa only [energy_diag_eq g hg] using h
    | have h : Δ g x = ∑ i, fderiv ℝ (fderiv ℝ g) x (b i) (b i) := by exact?
      simpa only [iteratedFDeriv_two_apply] using h
    | unfold laplacian
      first
      | simp [canonicalCovariantTensor_eq_sum b, tuple_eq]
      | exact?
    all_goals simp only [Finset.sum_apply, tuple_eq]
    all_goals apply Finset.sum_congr rfl
    all_goals intro i _
    all_goals first | rfl | (congr 1; funext j; fin_cases j <;> rfl)
  let k : V₃ → ℝ := fun y => ⟪d y, d y⟫_ℝ
  have hk : ContDiff ℝ ∞ k := hd.inner ℝ hd
  have hsum (s : Finset (Fin 3)) :
      ∑ i ∈ s, iteratedFDeriv ℝ 2 k x (fun _ => b i) =
        2 * ⟪∑ i ∈ s, iteratedFDeriv ℝ 2 d x (fun _ => b i), d x⟫_ℝ +
          2 * ∑ i ∈ s, ‖fderiv ℝ d x (b i)‖ ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi, inner_add_left]
      have h := relative_energy_hessian_diagonal d hd x (b i)
      change iteratedFDeriv ℝ 2 k x (fun _ => b i) = _ at h
      rw [h, ih]
      ring
  change Δ k x = _
  rw [lap k hk, lap d hd]
  exact hsum Finset.univ



end Problem
