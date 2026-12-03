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

set_option maxHeartbeats 2000000 in
/-- If enstrophy is unbounded on every tail, the remaining drop of compensated
energy is bounded below by a constant times `sqrt (T - t)`. -/
theorem forced_enstrophy_blowup_requires_energy_drop
    {T c d a b : ℝ} {E Y : ℝ → ℝ}
    (hc : 0 < c) (hd : 0 < d) (ha : 0 ≤ a) (hb : 0 < b)
    (hE : ∀ t ∈ Ico 0 T, 0 ≤ E t) (hY : ∀ t ∈ Ico 0 T, 0 ≤ Y t)
    (hODE : ∀ t ∈ Ico 0 T, ∃ e y : ℝ,
      HasDerivWithinAt E e (Ico 0 T) t ∧
      HasDerivWithinAt Y y (Ico 0 T) t ∧
      e ≤ -d * Y t + a / (1+t)^3 ∧
      y ≤ c * (Y t)^3 + b / (1+t)^6)
    (hblow : ∀ t ∈ Ico 0 T, ∀ B : ℝ, ∃ s ∈ Ico 0 T, t ≤ s ∧ B < Y s) :
    let A := fun s : ℝ => E s + a/2/(1+s)^2 + d*b/20/(1+s)^4
    ∀ t ∈ Ico 0 T,
      let R := A t - sInf (A '' Ico 0 T)
      let Z := Y t + b/5/(1+t)^5
      d ≤ c * R * Z ∧ 2*d^2*(T-t) ≤ c * R^2 := by
  let S := Ico (0 : ℝ) T
  let A := fun t : ℝ => E t + a/2/(1+t)^2 + d*b/20/(1+t)^4
  let L := sInf (A '' S)
  let U := fun t : ℝ => A t - L
  let V := fun t : ℝ => Y t + b/5/(1+t)^5
  change ∀ t ∈ S, d ≤ c * U t * V t ∧ 2*d^2*(T-t) ≤ c * (U t)^2
  have hlower : BddBelow (A '' S) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht0 : 0 ≤ t := ht.1
    have he := hE t ht
    dsimp [A]
    positivity
  have hU (t : ℝ) (ht : t ∈ S) : 0 ≤ U t :=
    sub_nonneg.mpr (csInf_le hlower ⟨t, ht, rfl⟩)
  have hV (t : ℝ) (ht : t ∈ S) : 0 < V t := by
    have ht0 : 0 ≤ t := ht.1
    have hy := hY t ht
    dsimp [V]
    positivity
  have hYV (t : ℝ) (ht : t ∈ S) : Y t ≤ V t := by
    have ht0 : 0 ≤ t := ht.1
    change Y t ≤ Y t + b/5/(1+t)^5
    exact le_add_of_nonneg_right (by positivity)
  have hUV (t : ℝ) (ht : t ∈ S) : ∃ u v : ℝ,
      HasDerivWithinAt U u S t ∧ HasDerivWithinAt V v S t ∧
      u ≤ -d * V t ∧ v ≤ c * (V t)^3 := by
    obtain ⟨e, y, he, hy, he', hy'⟩ := hODE t ht
    have ht0 : 0 ≤ t := ht.1
    have hn : 1+t ≠ 0 := by linarith
    have hlin := (hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)
    change HasDerivAt (fun s : ℝ => 1+s) ((0 : ℝ)+1) t at hlin
    rw [zero_add] at hlin
    have h₂ : HasDerivAt (fun s : ℝ => a/2/(1+s)^2) (-(a/(1+t)^3)) t := by
      convert (hasDerivAt_const t (a/2)).div (hlin.pow 2) (pow_ne_zero 2 hn) using 1 <;>
        first | rfl | (try norm_num [Pi.pow_apply]) <;> field_simp [hn] <;> ring
    have h₄ : HasDerivAt (fun s : ℝ => d*b/20/(1+s)^4) (-(d*(b/5/(1+t)^5))) t := by
      convert (hasDerivAt_const t (d*b/20)).div (hlin.pow 4) (pow_ne_zero 4 hn) using 1 <;>
        first | rfl | (try norm_num [Pi.pow_apply]) <;> field_simp [hn] <;> ring
    have h₅ : HasDerivAt (fun s : ℝ => b/5/(1+s)^5) (-(b/(1+t)^6)) t := by
      convert (hasDerivAt_const t (b/5)).div (hlin.pow 5) (pow_ne_zero 5 hn) using 1 <;>
        first | rfl | (try norm_num [Pi.pow_apply]) <;> field_simp [hn] <;> ring
    refine ⟨_, _, (((he.add h₂.hasDerivWithinAt).add h₄.hasDerivWithinAt).sub
      (hasDerivAt_const t L).hasDerivWithinAt), hy.add h₅.hasDerivWithinAt, ?_, ?_⟩
    · dsimp only [V]
      linarith only [he']
    · have hpow := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (hY t ht) (hYV t ht) 3) hc.le
      linarith only [hy', hpow]
  have anti (F : ℝ → ℝ)
      (h : ∀ t ∈ S, ∃ r : ℝ, HasDerivWithinAt F r S t ∧ r ≤ 0) :
      AntitoneOn F S := by
    apply antitoneOn_of_deriv_nonpos (show Convex ℝ S from convex_Ico _ _)
    · intro t ht
      obtain ⟨r, hr, _⟩ := h t ht
      exact hr.continuousWithinAt
    · intro t ht
      obtain ⟨r, hr, _⟩ := h t (interior_subset ht)
      exact (hr.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨r, hr, hr0⟩ := h t (interior_subset ht)
      simpa only [(hr.hasDerivAt (mem_interior_iff_mem_nhds.mp ht)).deriv] using hr0
  let Q := fun t : ℝ => c * U t - d / V t
  have hQ : AntitoneOn Q S := by
    apply anti
    intro t ht
    obtain ⟨u, v, hu, hv, hu', hv'⟩ := hUV t ht
    refine ⟨_, ((hasDerivAt_const t c).hasDerivWithinAt.mul hu).sub
      ((hasDerivAt_const t d).hasDerivWithinAt.div hv (hV t ht).ne'), ?_⟩
    simp only [zero_mul, zero_add, zero_sub]
    apply sub_nonpos.mpr
    apply (le_div_iff₀ (sq_pos_of_pos (hV t ht))).mpr
    calc
      c * u * (V t)^2 ≤ (c * (-d * V t)) * (V t)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' hc.le) (sq_nonneg _)
      _ ≤ -(d*v) := by linarith only [mul_le_mul_of_nonneg_left hv' hd.le]
  have hprod (t : ℝ) (ht : t ∈ S) : d ≤ c * U t * V t := by
    have hnon : 0 ≤ Q t := by
      by_contra! hneg
      obtain ⟨s, hs, hts, hlarge⟩ := hblow t ht (d / (-Q t))
      have hlt := (div_lt_iff₀ (neg_pos.mpr hneg)).mp (hlarge.trans_le (hYV s hs))
      have hsmall : d / V s < -Q t :=
        (div_lt_iff₀ (hV s hs)).mpr (by linarith only [hlt])
      have hqs := hQ ht hs hts
      change c * U s - d / V s ≤ Q t at hqs
      linarith only [hsmall, hqs, mul_nonneg hc.le (hU s hs)]
    change 0 ≤ c * U t - d / V t at hnon
    exact (div_le_iff₀ (hV t ht)).mp (sub_nonneg.mp hnon)
  let G := fun t : ℝ => c * (U t)^2 + 2*d^2*t
  have hG : AntitoneOn G S := by
    apply anti
    intro t ht
    obtain ⟨u, v, hu, _, hu', _⟩ := hUV t ht
    have hGder (k : ℝ) : HasDerivWithinAt (fun s : ℝ => c * (U s)^2 + k*s)
        (c * (2 * U t * u) + k) S t := by
      have h := ((hasDerivAt_const t c).hasDerivWithinAt.mul (hu.pow 2)).add
        ((hasDerivAt_const t k).hasDerivWithinAt.mul (hasDerivAt_id t).hasDerivWithinAt)
      convert h using 1 <;> first
        | rfl
        | (simp only [zero_mul, zero_add, add_zero, mul_zero, mul_one, one_mul,
            Nat.cast_ofNat, Nat.reduceSub, pow_one] <;> ring)
    refine ⟨c * (2 * U t * u) + 2*d^2, hGder (2*d^2), ?_⟩
    have h₁ := mul_le_mul_of_nonneg_left hu' (mul_nonneg hc.le (hU t ht))
    have h₂ := mul_le_mul_of_nonneg_left (hprod t ht) hd.le
    linarith only [h₁, h₂]
  intro t ht
  refine ⟨hprod t ht, ?_⟩
  have hd₂ : 0 < 2*d^2 := by positivity
  by_contra! hbad
  have hroom : t + c*(U t)^2/(2*d^2) < T := by
    have hlt : c*(U t)^2/(2*d^2) < T-t :=
      (div_lt_iff₀ hd₂).mpr (by linarith only [hbad])
    linarith only [hlt]
  obtain ⟨s, hs₁, hs₂⟩ := exists_between hroom
  have hts : t ≤ s := by
    have hn : 0 ≤ c*(U t)^2/(2*d^2) := by positivity
    linarith only [hn, hs₁]
  have hs : s ∈ S := ⟨ht.1.trans hts, hs₂⟩
  have hgs := hG ht hs hts
  change c * (U s)^2 + 2*d^2*s ≤ c * (U t)^2 + 2*d^2*t at hgs
  have hlt : c*(U t)^2/(2*d^2) < s-t := by linarith only [hs₁]
  nlinarith only [hgs, (div_lt_iff₀ hd₂).mp hlt, mul_nonneg hc.le (sq_nonneg (U s))]



end Problem
