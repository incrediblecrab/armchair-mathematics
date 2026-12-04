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

open Set
open scoped RealInnerProductSpace

theorem galerkin_critical_form {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (z transport stretch : V) {W G S Z X Y : ℝ}
    (hW : 0 ≤ W) (hG : 0 ≤ G) (hS : 0 ≤ S)
    (ht : ‖transport‖ ≤ W * ‖z‖) (hs : ‖stretch‖ ≤ G * Z)
    (hemb : Z ≤ S * ‖z‖) (hint : ‖z‖^2 ≤ X * Y) :
    |⟪z, transport + stretch⟫_ℝ| ≤ (W + S*G) * (X*Y) := by
  calc
    _ ≤ ‖z‖ * ‖transport + stretch‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖transport‖ + ‖stretch‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ ≤ ‖z‖ * (W * ‖z‖ + G * (S * ‖z‖)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add ht (hs.trans (mul_le_mul_of_nonneg_left hemb hG))) (norm_nonneg _)
    _ = (W + S*G) * ‖z‖^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hint (add_nonneg hW (mul_nonneg hS hG))

private theorem galerkin_min_metrics {r s M : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hdiff : |s-r| ≤ M) (hclose : M ≤ min r s) :
    min r s ≤ Real.sqrt (r*s) ∧ s+r ≤ 3 * min r s := by
  constructor
  · apply Real.le_sqrt_of_sq_le
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hr.le hs.le) hr.le
  · rcases le_total r s with h | h
    · rw [min_eq_left h] at hclose ⊢
      linarith only [hclose, (abs_le.mp hdiff).2]
    · rw [min_eq_right h] at hclose ⊢
      linarith only [hclose, (abs_le.mp hdiff).1]

set_option maxHeartbeats 1600000 in
theorem galerkin_signed_pair {r s M W T F B : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hW : 0 ≤ W)
    (hdiff : |s-r| ≤ M) (hclose : M ≤ min r s)
    (ht : |T| ≤ min r s * W) (hf : |F| ≤ M*W) (hb : |B| ≤ M*W) :
    |(s*(T+F) + r*(-T+B)) / (2*Real.sqrt (r*s))| ≤ 2*M*W := by
  have hM : 0 ≤ M := (abs_nonneg _).trans hdiff
  obtain ⟨hgm, hsum⟩ := galerkin_min_metrics hr hs hdiff hclose
  have hpos : 0 < 2*Real.sqrt (r*s) :=
    mul_pos (by norm_num) (Real.sqrt_pos.2 (mul_pos hr hs))
  rw [abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  calc
    |s*(T+F) + r*(-T+B)| = |(s-r)*T + s*F + r*B| := congrArg abs (by ring)
    _ ≤ |(s-r)*T + s*F| + |r*B| := abs_add_le _ _
    _ ≤ (|(s-r)*T| + |s*F|) + |r*B| := add_le_add_right (abs_add_le _ _) _
    _ = |s-r| * |T| + s * |F| + r * |B| := by
      simp only [abs_mul, abs_of_pos hs, abs_of_pos hr]
    _ ≤ M*(min r s * W) + s*(M*W) + r*(M*W) :=
      add_le_add (add_le_add (mul_le_mul hdiff ht (abs_nonneg _) hM)
        (mul_le_mul_of_nonneg_left hf hs.le)) (mul_le_mul_of_nonneg_left hb hr.le)
    _ = (min r s + (s+r)) * (M*W) := by ring
    _ ≤ (min r s + 3 * min r s) * (M*W) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl hsum) (mul_nonneg hM hW)
    _ = (2*M*W)*(2 * min r s) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hgm (show (0:ℝ) ≤ 2 by norm_num))
      (mul_nonneg (mul_nonneg (by norm_num) hM) hW)

theorem galerkin_first_exit {E F : ℝ → ℝ} {T θ : ℝ}
    (hE : Continuous E) (hF : ContinuousOn F (Icc 0 T))
    (hd : ∀ x ∈ Ioo 0 T, E x ≤ θ →
      DifferentiableAt ℝ F x ∧ deriv F x ≤ 0)
    (hmargin : ∀ x ∈ Icc 0 T, F x ≤ F 0 → E x < θ) :
    ∀ t ∈ Icc 0 T, F t ≤ F 0 ∧ E t < θ := by
  intro t ht
  have compare (s : ℝ) (hs : s ∈ Icc 0 t) (h : ∀ x ∈ Ioo 0 s, E x ≤ θ) :
      F s ≤ F 0 := by
    have hc : ContinuousOn F (Icc 0 s) :=
      hF.mono fun _ hx => ⟨hx.1, hx.2.trans (hs.2.trans ht.2)⟩
    have hxder (x : ℝ) (hx : x ∈ interior (Icc 0 s)) :
        DifferentiableAt ℝ F x ∧ deriv F x ≤ 0 := by
      rw [interior_Icc] at hx
      exact hd x ⟨hx.1, hx.2.trans_le (hs.2.trans ht.2)⟩ (h x hx)
    have hanti : AntitoneOn F (Icc 0 s) := antitoneOn_of_deriv_nonpos
      (convex_Icc 0 s) hc (fun x hx => (hxder x hx).1.differentiableWithinAt)
      (fun x hx => (hxder x hx).2)
    exact hanti ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
  have safe : ∀ s ∈ Icc 0 t, E s < θ := by
    by_contra! bad
    obtain ⟨s, hs, hbad⟩ := bad
    let D := Icc 0 t ∩ {x | θ ≤ E x}
    have hD : IsCompact D := isCompact_Icc.inter_right (isClosed_le continuous_const hE)
    obtain ⟨c, hc, hmin⟩ := hD.exists_isMinOn (f := id) ⟨s, hs, hbad⟩ continuous_id.continuousOn
    have before (x : ℝ) (hx : x ∈ Ioo 0 c) : E x ≤ θ := by
      by_contra! h
      have hxD : x ∈ D := ⟨⟨hx.1.le, hx.2.le.trans hc.1.2⟩, h.le⟩
      have hcx : c ≤ x := hmin hxD
      exact hx.2.not_ge hcx
    exact (hmargin c ⟨hc.1.1, hc.1.2.trans ht.2⟩ (compare c hc.1 before)).not_ge hc.2
  exact ⟨compare t ⟨ht.1, le_rfl⟩ (fun x hx => (safe x ⟨hx.1.le, hx.2.le⟩).le),
    safe t ⟨ht.1, le_rfl⟩⟩

theorem galerkin_weighted_certificate {E m G σ R : ℝ → ℝ} {T θ ν : ℝ}
    (hE : Continuous E) (hm : ContinuousOn m (Icc 0 T)) (hG : ContinuousOn G (Icc 0 T))
    (hmpos : ∀ t ∈ Icc 0 T, 0 < m t)
    (hd : ∀ t ∈ Ioo 0 T, E t ≤ θ → DifferentiableAt ℝ E t ∧
      deriv E t ≤ 2*σ t*E t + 2*(R t)^2/ν)
    (hmd : ∀ t ∈ Ioo 0 T, HasDerivAt m (-(2*σ t)*m t) t)
    (hGd : ∀ t ∈ Ioo 0 T, HasDerivAt G (m t*(2*(R t)^2/ν)) t)
    (hmargin : ∀ t ∈ Icc 0 T, m 0 * E 0 + (G t-G 0) < m t * θ) :
    ∀ t ∈ Icc 0 T, m t * E t ≤ m 0 * E 0 + (G t-G 0) ∧ E t < θ := by
  let F : ℝ → ℝ := m * E - G
  have hF : ContinuousOn F (Icc 0 T) := (hm.mul hE.continuousOn).sub hG
  have hFd (x : ℝ) (hx : x ∈ Ioo 0 T) (h : E x ≤ θ) :
      DifferentiableAt ℝ F x ∧ deriv F x ≤ 0 := by
    obtain ⟨he, hrate⟩ := hd x hx h
    have hp := (((hmd x hx).mul he.hasDerivAt).sub (hGd x hx))
    refine ⟨hp.differentiableAt, ?_⟩
    change deriv (m * E - G) x ≤ 0
    rw [hp.deriv]
    linarith only [mul_le_mul_of_nonneg_left hrate (hmpos x ⟨hx.1.le, hx.2.le⟩).le]
  have hsafe (x : ℝ) (hx : x ∈ Icc 0 T) (hf : F x ≤ F 0) : E x < θ := by
    change m x * E x - G x ≤ m 0 * E 0 - G 0 at hf
    by_contra! hn
    linarith only [hf, hmargin x hx, mul_le_mul_of_nonneg_left hn (hmpos x hx).le]
  intro t ht
  obtain ⟨h, hs⟩ := galerkin_first_exit hE hF hFd hsafe t ht
  change m t * E t - G t ≤ m 0 * E 0 - G 0 at h
  exact ⟨by linarith only [h], hs⟩



end Problem
