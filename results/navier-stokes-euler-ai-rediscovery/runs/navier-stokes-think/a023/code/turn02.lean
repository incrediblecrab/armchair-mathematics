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

open Set Filter
open scoped Topology

-- The constants are chosen before the profile: the estimate also applies
-- to sequences of different profiles with the same wall gap and drift bound.
set_option maxHeartbeats 2000000 in
theorem uniform_two_tilt_angular_momentum_force_floor
    {f : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hf : AdmissibleForce f)
    {l u ν M gap : ℝ} (hl : 0 ≤ l) (hν : 0 < ν)
    (hM : 0 ≤ M) (hgap : 0 < gap) :
    ∃ η > 0, ∃ C ≥ 0, ∀ (d e : ℝ) (G Gr Gz Grr Gzz : ℝ × ℝ → ℝ),
      Continuous G → Continuous Grr → Continuous Gzz →
      (∀ r z, HasDerivAt (fun s => G (s,z)) (Gr (r,z)) r) →
      (∀ r z, HasDerivAt (fun s => Gr (s,z)) (Grr (r,z)) r) →
      (∀ r z, HasDerivAt (fun s => G (r,s)) (Gz (r,z)) z) →
      (∀ r z, HasDerivAt (fun s => Gz (r,s)) (Gzz (r,z)) z) →
      ∀ w ∈ Icc l u ×ˢ Icc d e,
      (∀ q ∈ Icc l u ×ˢ Icc d e, q ∉ Ioo l u ×ˢ Ioo d e → G q + gap ≤ G w) →
      ∀ a : ℝ, ∃ q ∈ Ioo l u ×ˢ Ioo d e,
        ∀ b c : ℝ, |b| ≤ M → ∀ r ≥ (0 : ℝ), ∀ x t, 0 ≤ t →
          η - C * r^3 ≤
            (b + a*q.1) * Gr q + c * Gz q - ν * (Grr q + Gzz q)
              - r^3 * q.1 * ‖f x t‖ := by
  have jet {g g₁ g₂ : ℝ → ℝ} {A B s : ℝ} (hs : s ∈ Ioo A B)
      (h₁ : ∀ y, HasDerivAt g (g₁ y) y)
      (h₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) (hc : Continuous g₂)
      (hm : ∀ y ∈ Icc A B, g y ≤ g s) :
      g₁ s = 0 ∧ g₂ s ≤ 0 := by
    have hloc : IsLocalMax g s := by
      change ∀ᶠ y in 𝓝 s, g y ≤ g s
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact hm y ⟨hy.1.le, hy.2.le⟩
    have hzero : g₁ s = 0 := by
      first
      | exact hloc.hasDerivAt_eq_zero (h₁ s)
      | exact (h₁ s).deriv.symm.trans hloc.deriv_eq_zero
      | exact (h₁ s).deriv.symm.trans (hloc.deriv_eq_zero (h₁ s).differentiableAt)
    refine ⟨hzero, le_of_not_gt fun hpos => ?_⟩
    have hn : {y : ℝ | 0 < g₂ y} ∈ 𝓝 s :=
      (isOpen_lt continuous_const hc).mem_nhds hpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    let v := min B (s + ε/2)
    have hsv : s < v := lt_min hs.2 (by linarith)
    have hvB : v ≤ B := min_le_left _ _
    have hvε : v ≤ s + ε/2 := min_le_right _ _
    obtain ⟨y, hy, hys⟩ := exists_deriv_eq_slope g hsv
      (fun z _ => (h₁ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₁ z).differentiableAt.differentiableWithinAt)
    rw [(h₁ y).deriv] at hys
    have hyle : g₁ y ≤ 0 := hys.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm v ⟨hs.1.le.trans hsv.le, hvB⟩)) (sub_nonneg.mpr hsv.le))
    obtain ⟨z, hz, hzs⟩ := exists_deriv_eq_slope g₁ hy.1
      (fun z _ => (h₂ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₂ z).differentiableAt.differentiableWithinAt)
    rw [(h₂ z).deriv, hzero, sub_zero] at hzs
    have hzb : z ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      linarith [hz.2, hy.2]
    exact (not_lt_of_ge (hzs.trans_le
      (div_nonpos_of_nonpos_of_nonneg hyle (sub_nonneg.mpr hy.1.le)))) (hball hzb)

  let K := (M+1)/ν
  have hK : 0 < K := div_pos (by linarith) hν
  have hνK : ν*K = M+1 := by
    dsimp [K]
    field_simp [hν.ne'] <;> ring
  let η := K * ((gap/2) * Real.exp (-(K*u) - K*u))
  have hη : 0 < η := by
    dsimp only [η]
    positivity
  obtain ⟨C₀, hC₀⟩ := hf.decay 0 0
  have hfx (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (ht : 0 ≤ t) :
      ‖f x t‖ ≤ C₀ := by
    have h : ‖(↿f) (x,t)‖ ≤ C₀ := by simpa using hC₀ x t ht
    change ‖f x t‖ ≤ C₀ at h
    exact h
  refine ⟨η, hη, max u 0 * max C₀ 0,
    mul_nonneg (le_max_right _ _) (le_max_right _ _), ?_⟩
  intro d e G Gr Gz Grr Gzz hG hrr hzz hr₁ hr₂ hz₁ hz₂ w hw hwall a

  have tilt (k : ℝ) (hk : |k| = K) (hak : a*k ≤ 0) :
      ∃ q ∈ Ioo l u ×ˢ Ioo d e, ∀ b c : ℝ, |b| ≤ M →
        η ≤ (b + a*q.1)*Gr q + c*Gz q - ν*(Grr q + Gzz q) := by
    let H : ℝ → ℝ := fun s => (gap/2) * Real.exp (k*s - K*u)
    have hHpos (s : ℝ) : 0 < H s := by dsimp [H]; positivity
    have hH₁ (s : ℝ) : HasDerivAt H (k * H s) s := by
      have hlin : HasDerivAt (fun y : ℝ => k*y - K*u) k s := by
        simpa using (((hasDerivAt_id s).const_mul k).sub_const (K*u))
      have h := (((Real.hasDerivAt_exp (k*s - K*u)).comp s hlin).const_mul (gap/2))
      convert h using 1 <;> first | rfl | dsimp [H, Function.comp_def] <;> ring
    have hHC : Continuous H := continuous_iff_continuousAt.mpr
      fun s => (hH₁ s).continuousAt
    have hHle (s : ℝ) (hs : s ∈ Icc l u) : H s ≤ gap/2 := by
      have hks : k*s ≤ K*u :=
        (mul_le_mul_of_nonneg_right ((le_abs_self k).trans_eq hk) (hl.trans hs.1)).trans
          (mul_le_mul_of_nonneg_left hs.2 hK.le)
      simpa only [H, Real.exp_zero, mul_one] using
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_nonpos.mpr hks))
          (show 0 ≤ gap/2 by positivity)
    let F : ℝ × ℝ → ℝ := fun q => G q + H q.1
    have hFC : Continuous F := hG.add (hHC.comp continuous_fst)
    have hcomp : IsCompact (Icc l u ×ˢ Icc d e) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨q, hq, hmax⟩ := hcomp.exists_isMaxOn ⟨w, hw⟩ hFC.continuousOn
    have hm (y : ℝ × ℝ) (hy : y ∈ Icc l u ×ˢ Icc d e) : F y ≤ F q := by
      first | exact hmax hy | exact hmax y hy
    have hqi : q ∈ Ioo l u ×ˢ Ioo d e := by
      by_contra hout
      have hcmp := hm w hw
      change G w + H w.1 ≤ G q + H q.1 at hcmp
      linarith only [hcmp, hwall q hq hout, hHle q.1 hq.1, hHpos w.1, hgap]
    have hgr : Gr q + k*H q.1 = 0 ∧ Grr q + k*(k*H q.1) ≤ 0 := by
      apply jet (g := fun s => F (s,q.2))
        (g₁ := fun s => Gr (s,q.2) + k*H s)
        (g₂ := fun s => Grr (s,q.2) + k*(k*H s)) hqi.1
      · intro s
        exact (hr₁ s q.2).add (hH₁ s)
      · intro s
        exact (hr₂ s q.2).add ((hH₁ s).const_mul k)
      · fun_prop
      · intro s hs
        exact hm (s,q.2) ⟨hs, hq.2⟩
    have hgz : Gz q = 0 ∧ Gzz q ≤ 0 := by
      apply jet (g := fun s => F (q.1,s))
        (g₁ := fun s => Gz (q.1,s)) (g₂ := fun s => Gzz (q.1,s)) hqi.2
      · intro s
        exact (hz₁ q.1 s).add_const (H q.1)
      · intro s
        exact hz₂ q.1 s
      · fun_prop
      · intro s hs
        exact hm (q.1,s) ⟨hq.1, hs⟩
    have hlo : -K ≤ k := by simpa only [hk] using neg_abs_le k
    have hkl : -(K*u) ≤ k*q.1 := calc
      -(K*u) ≤ -(K*q.1) := neg_le_neg (mul_le_mul_of_nonneg_left hq.1.2 hK.le)
      _ = (-K)*q.1 := by ring
      _ ≤ k*q.1 := mul_le_mul_of_nonneg_right hlo (hl.trans hq.1.1)
    have hηq : η ≤ K * H q.1 :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_sub_right hkl (K*u)))
          (show 0 ≤ gap/2 by positivity)) hK.le
    refine ⟨q, hqi, ?_⟩
    intro b c hb
    apply hηq.trans
    have hkb : k*b ≤ K*M := calc
      k*b ≤ |k*b| := le_abs_self _
      _ = K*|b| := by rw [abs_mul, hk]
      _ ≤ K*M := mul_le_mul_of_nonneg_left hb hK.le
    have hsq : k*k = K*K := calc
      k*k = |k*k| := (abs_of_nonneg (mul_self_nonneg k)).symm
      _ = K*K := by rw [abs_mul, hk]
    have hcoef : K ≤ ν*(k*k) - (b + a*q.1)*k := by
      rw [hsq]
      nlinarith only [hkb, mul_nonpos_of_nonpos_of_nonneg hak (hl.trans hq.1.1),
        congrArg (fun y : ℝ => y*K) hνK]
    have hsec : Grr q + Gzz q ≤ -(k*(k*H q.1)) := by
      linarith only [hgr.2, hgz.2]
    have hfirst : Gr q = -(k*H q.1) := by linarith only [hgr.1]
    rw [hfirst, hgz.1, mul_zero, add_zero]
    nlinarith only [mul_le_mul_of_nonneg_right hcoef (hHpos q.1).le,
      mul_le_mul_of_nonneg_left hsec hν.le]

  have pick : ∃ q ∈ Ioo l u ×ˢ Ioo d e, ∀ b c : ℝ, |b| ≤ M →
      η ≤ (b + a*q.1)*Gr q + c*Gz q - ν*(Grr q + Gzz q) := by
    by_cases ha : a ≤ 0
    · exact tilt K (abs_of_pos hK) (mul_nonpos_of_nonpos_of_nonneg ha hK.le)
    · exact tilt (-K) (by rw [abs_neg, abs_of_pos hK])
        (mul_nonpos_of_nonneg_of_nonpos (le_of_not_ge ha) (neg_nonpos.mpr hK.le))
  obtain ⟨q, hq, hres⟩ := pick
  refine ⟨q, hq, ?_⟩
  intro b c hb r hr x t ht
  have hforce : q.1 * ‖f x t‖ ≤ max u 0 * max C₀ 0 :=
    mul_le_mul (hq.1.2.le.trans (le_max_left _ _)) ((hfx x t ht).trans (le_max_left _ _))
      (norm_nonneg _) (le_max_right _ _)
  nlinarith only [hres b c hb, mul_le_mul_of_nonneg_left hforce (pow_nonneg hr 3)]



end Problem
