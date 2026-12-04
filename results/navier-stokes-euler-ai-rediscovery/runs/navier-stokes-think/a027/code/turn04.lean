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

open ContDiff Set Filter InnerProductSpace
open scoped Topology RealInnerProductSpace Laplacian

section

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

private theorem interior_skew_deriv
    {nu : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (sol : NSGlobalSol nu u₀ f v p) (x : V₃) {t : ℝ} (ht : 0 < t) (a b : V₃) :
    let U := fun y => v y t
    let L := fderiv ℝ U x
    let G := fun y => nu • Δ U y + f y t
    let W := fun (y : V₃) (s : ℝ) =>
      ⟪b, fderiv ℝ (v · s) y a⟫_ℝ - ⟪a, fderiv ℝ (v · s) y b⟫_ℝ
    HasDerivAt (W x)
      (fderiv ℝ (fun y => ⟪b, G y⟫_ℝ) x a - fderiv ℝ (fun y => ⟪a, G y⟫_ℝ) x b +
        (⟪a, L (L b)⟫_ℝ - ⟪b, L (L a)⟫_ℝ) - fderiv ℝ (fun y => W y t) x (U x)) t := by
  classical
  let U : V₃ → V₃ := fun y => v y t
  let q : V₃ → ℝ := fun y => p y t
  let G := fun y => nu • Δ U y + f y t
  let L := fderiv ℝ U x
  let S := fderiv ℝ (fderiv ℝ U) x
  let H := fderiv ℝ (fderiv ℝ q) x
  let B (c : V₃) : V₃ →L[ℝ] ℝ := InnerProductSpace.toDual ℝ V₃ c
  let W (y : V₃) (s : ℝ) :=
    B b (fderiv ℝ (v · s) y a) - B a (fderiv ℝ (v · s) y b)
  change HasDerivAt (W x)
    (fderiv ℝ (fun y => B b (G y)) x a - fderiv ℝ (fun y => B a (G y)) x b +
      (B a (L (L b)) - B b (L (L a))) - fderiv ℝ (fun y => W y t) x (U x)) t

  let F : V₃ × ℝ → V₃ := fun z => v z.1 z.2
  let D := fderiv ℝ F
  let K := fderiv ℝ D (x,t)
  let e : V₃ × ℝ := (0,1)
  let X := (ContinuousLinearMap.id ℝ V₃).prod (0 : V₃ →L[ℝ] ℝ)
  let J := (0 : ℝ →L[ℝ] V₃).prod (ContinuousLinearMap.id ℝ ℝ)
  let ev (z : V₃ × ℝ) := (ContinuousLinearMap.id ℝ ((V₃ × ℝ) →L[ℝ] V₃)).flip z

  have diffD {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {z : E}
      (hg : ContDiffAt ℝ ∞ g z) :
      HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z := by
    have h₁ : ContDiffAt ℝ 1 (fderiv ℝ g) z := by
      first
      | exact hg.fderiv_right (by decide)
      | exact hg.fderiv_right (by simp)
      | fun_prop (disch := norm_num)
    exact (h₁.differentiableAt (by decide)).hasFDerivAt
  have symmD {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] {g : E → Y} {z : E}
      (hg : ContDiffAt ℝ ∞ g z) (c d : E) :
      fderiv ℝ (fderiv ℝ g) z c d = fderiv ℝ (fderiv ℝ g) z d c := by
    have h₂ : ContDiffAt ℝ 2 g z := hg.of_le (by decide)
    exact (h₂.isSymmSndFDerivAt (by simp)) c d

  have hF (y : V₃) (s : ℝ) (hs : 0 < s) : ContDiffAt ℝ ∞ F (y,s) := by
    apply sol.velocity_smooth.contDiffAt
    exact prod_mem_nhds (by simp) (Ici_mem_nhds hs)
  have hm : MapsTo (fun y : V₃ => (y,t)) univ (univ ×ˢ Ici 0) :=
    fun y _ => ⟨mem_univ y, ht.le⟩
  have hi : ContDiffOn ℝ ∞ (fun y : V₃ => (y,t)) univ := by fun_prop
  have hU : ContDiff ℝ ∞ U := contDiffOn_univ.mp (sol.velocity_smooth.comp hi hm)
  have hq : ContDiff ℝ ∞ q := contDiffOn_univ.mp (sol.pressure_smooth.comp hi hm)
  have hD : HasFDerivAt D K (x,t) := diffD (hF x t ht)
  have hL : HasFDerivAt U L x := (hU.differentiable (by decide) x).hasFDerivAt
  have hS : HasFDerivAt (fderiv ℝ U) S x := diffD hU.contDiffAt
  have hH : HasFDerivAt (fderiv ℝ q) H x := diffD hq.contDiffAt

  have hxmap (y : V₃) (s : ℝ) : HasFDerivAt (fun z : V₃ => (z,s)) X y := by
    first
    | exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const y s)
    | exact (hasFDerivAt_id y).prod (hasFDerivAt_const y s)
  have htmap (y : V₃) (s : ℝ) : HasFDerivAt (fun r : ℝ => (y,r)) J s := by
    first
    | exact (hasFDerivAt_const s y).prodMk (hasFDerivAt_id s)
    | exact (hasFDerivAt_const s y).prod (hasFDerivAt_id s)
  have hxdir (s : ℝ) (hs : 0 < s) (d : V₃) :
      fderiv ℝ (v · s) x d = D (x,s) (d,0) := by
    have h := ((hF x s hs).differentiableAt (by decide)).hasFDerivAt
    have hp : HasFDerivAt (v · s) ((D (x,s)).comp X) x := h.comp x (hxmap x s)
    exact congrArg (fun l : V₃ →L[ℝ] V₃ => l d) hp.fderiv
  have htdir (y : V₃) : derivWithin (v y) (Ici 0) t = D (y,t) e := by
    have h := ((hF y t ht).differentiableAt (by decide)).hasFDerivAt
    have hp : HasFDerivAt (v y) ((D (y,t)).comp J) t := h.comp t (htmap y t)
    have hd : HasDerivAt (v y) (D (y,t) e) t := hp.hasDerivAt
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    exact hd.deriv
  have hwtime (c d : V₃) :
      HasDerivAt (fun s => B c (fderiv ℝ (v · s) x d)) (B c (K e (d,0))) t := by
    have h₁ := (ev (d,0)).hasFDerivAt.comp t (hD.comp t (htmap x t))
    have h₂ : HasDerivAt (fun s => B c (D (x,s) (d,0))) (B c (K e (d,0))) t :=
      ((B c).hasFDerivAt.comp t h₁).hasDerivAt
    apply h₂.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [hxdir s hs d]
  have hWt : HasDerivAt (W x) (B b (K e (a,0)) - B a (K e (b,0))) t :=
    (hwtime b a).sub (hwtime a b)

  have hgrad (c y : V₃) : B c (gradient q y) = fderiv ℝ q y c := by
    change ⟪c, gradient q y⟫_ℝ = _
    rw [real_inner_comm]
    exact congrArg (fun l : V₃ →L[ℝ] ℝ => l c)
      ((InnerProductSpace.toDual ℝ V₃).apply_symm_apply (fderiv ℝ q y))
  have hsource (y : V₃) : G y = D (y,t) e + fderiv ℝ U y (U y) + gradient q y := by
    have he := sol.equation y t ht.le
    change derivWithin (v y) (Ici 0) t + fderiv ℝ U y (U y) =
      nu • Δ U y - gradient q y + f y t at he
    rw [← htdir y, he]
    dsimp only [G]
    abel
  have hcst (c : V₃) :
      HasFDerivAt (fun _ : V₃ => c) (0 : V₃ →L[ℝ] V₃) x := hasFDerivAt_const _ _
  have hwork (c d : V₃) :
      fderiv ℝ (fun y => B c (G y)) x d =
        B c (K (d,0) e) + B c (L (L d) + S d (U x)) + H d c := by
    have heq : (fun y => B c (G y)) = fun y =>
        B c (D (y,t) e) + B c (fderiv ℝ U y (U y)) + fderiv ℝ q y c := by
      funext y
      simp only [hsource, map_add, hgrad]
    have htime := (B c).hasFDerivAt.comp x
      ((ev e).hasFDerivAt.comp x (hD.comp x (hxmap x t)))
    have hv := (B c).hasFDerivAt.comp x (hS.clm_apply hL)
    have hp := hH.clm_apply (hcst c)
    have eq := congrArg (fun l : V₃ →L[ℝ] ℝ => l d) ((htime.add hv).add hp).fderiv
    rw [heq]
    change fderiv ℝ (fun y => B c (D (y,t) e) + B c (fderiv ℝ U y (U y)) +
        fderiv ℝ q y c) x d =
      B c (K (d,0) e) + B c (L (L d) + S d (U x)) +
        (fderiv ℝ q x (0 : V₃) + H d c) at eq
    simpa only [map_zero, zero_add] using eq
  have htransport (d : V₃) :
      fderiv ℝ (fun y => W y t) x d = B b (S d a) - B a (S d b) := by
    have ha := (B b).hasFDerivAt.comp x (hS.clm_apply (hcst a))
    have hb := (B a).hasFDerivAt.comp x (hS.clm_apply (hcst b))
    have eq := congrArg (fun l : V₃ →L[ℝ] ℝ => l d) (ha.sub hb).fderiv
    change fderiv ℝ (fun y => W y t) x d =
      B b (L (0 : V₃) + S d a) - B a (L (0 : V₃) + S d b) at eq
    simpa only [map_zero, zero_add] using eq

  have hqab : H a b = H b a := symmD hq.contDiffAt a b
  have hUa : S (U x) a = S a (U x) := symmD hU.contDiffAt (U x) a
  have hUb : S (U x) b = S b (U x) := symmD hU.contDiffAt (U x) b
  have hta : K (a,0) e = K e (a,0) := symmD (hF x t ht) (a,0) e
  have htb : K (b,0) e = K e (b,0) := symmD (hF x t ht) (b,0) e
  rw [hwork b a, hwork a b, htransport, hqab, hUa, hUb, hta, htb]
  convert hWt using 1 <;> simp only [map_add] <;> ring

private theorem subriccati_time {w R : ℝ → ℝ} {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hws : 0 < w s)
    (hd : ∀ t, 0 < t → HasDerivAt w (R t) t) :
    ∃ t ∈ Ioo s (s + 1 / (c * w s)), R t < c * (w t)^2 := by
  let T := s + 1 / (c * w s)
  have hT : s < T := lt_add_of_pos_right _ (one_div_pos.mpr (mul_pos hc hws))
  change ∃ t ∈ Ioo s T, R t < c * (w t)^2
  by_contra hn
  have hR (t : ℝ) (ht : t ∈ Ioo s T) : c * (w t)^2 ≤ R t :=
    le_of_not_gt fun h => hn ⟨t, ht, h⟩
  have hw : ContinuousOn w (Icc s T) :=
    fun t ht => (hd t (hs.trans_le ht.1)).continuousAt.continuousWithinAt
  have hm : MonotoneOn w (Icc s T) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hw
    · intro t ht
      rw [interior_Icc] at ht
      exact (hd t (hs.trans ht.1)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t (hs.trans ht.1)).deriv]
      exact (mul_nonneg hc.le (sq_nonneg _)).trans (hR t ht)
  have hpos (t : ℝ) (ht : t ∈ Icc s T) : 0 < w t :=
    hws.trans_le (hm ⟨le_rfl, hT.le⟩ ht ht.1)
  let g (t : ℝ) := 1 / w t + c * t
  have hg (t : ℝ) (ht : t ∈ Icc s T) :
      HasDerivAt g (-(R t / (w t)^2) + c) t := by
    have hi := (hasDerivAt_const t (1 : ℝ)).div (hd t (hs.trans_le ht.1)) (hpos t ht).ne'
    have hl := (hasDerivAt_const t c).mul (hasDerivAt_id t)
    convert hi.add hl using 1 <;> first | rfl | (simp [g, neg_div] <;> ring)
  have ha : AntitoneOn g (Icc s T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hg t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have htc : t ∈ Icc s T := ⟨ht.1.le, ht.2.le⟩
      have hp : 0 < (w t)^2 := pow_pos (hpos t htc) _
      have hdiv : c ≤ R t / (w t)^2 := (le_div_iff₀ hp).2 (hR t ht)
      rw [(hg t htc).deriv]
      linarith only [hdiv]
  have hend := ha (show s ∈ Icc s T from ⟨le_rfl, hT.le⟩)
    (show T ∈ Icc s T from ⟨hT.le, le_rfl⟩) hT.le
  have heq : c * T = c * s + 1 / w s := by
    dsimp only [T]
    field_simp [hc.ne', hws.ne'] <;> ring
  change 1 / w T + c * T ≤ 1 / w s + c * s at hend
  rw [heq] at hend
  linarith only [hend, one_div_pos.mpr (hpos T ⟨hT.le, le_rfl⟩)]

/-- At a fixed probe with positive vorticity component, the purely spatial
production must fall strictly below the Riccati rate before its blow-up time.
The production includes transport, viscosity, and forcing; no pressure or
time derivative enters the test. -/
theorem NSGlobalSol.exists_spatial_stretching_deficit
    {nu : ℝ} {u₀ : V₃ → V₃} {f v : V₃ → ℝ → V₃} {p : V₃ → ℝ → ℝ}
    (sol : NSGlobalSol nu u₀ f v p) (x a b : V₃) {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c) :
    let L := fun (y : V₃) (t : ℝ) => fderiv ℝ (v · t) y
    let W := fun (y : V₃) (t : ℝ) => ⟪b, L y t a⟫_ℝ - ⟪a, L y t b⟫_ℝ
    let G := fun (y : V₃) (t : ℝ) => nu • Δ (v · t) y + f y t
    let R := fun t =>
      fderiv ℝ (fun y => ⟪b, G y t⟫_ℝ) x a - fderiv ℝ (fun y => ⟪a, G y t⟫_ℝ) x b +
        (⟪a, L x t (L x t b)⟫_ℝ - ⟪b, L x t (L x t a)⟫_ℝ) -
        fderiv ℝ (fun y => W y t) x (v x t)
    0 < W x s → ∃ t ∈ Ioo s (s + 1 / (c * W x s)), R t < c * (W x t)^2 := by
  intro L W G R hw
  exact subriccati_time (w := W x) (R := R) hs hc hw
    (fun t ht => interior_skew_deriv sol x ht a b)

end



end Problem
