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

-- A parabolic estimate for evolving angular-momentum profiles. The radial
-- drift only needs a lower bound: an outward dilation and the term ν/ρ
-- cost nothing. Reverse dilation costs β in the scalar comparison equation.
-- In particular, with zero wall, F = β = 0 and A(t) = D exp(-μt),
-- the estimate excludes a persistent positive peak, even for changing profiles.
set_option maxHeartbeats 4000000 in
theorem angular_momentum_parabolic_escape
    {ν M u : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    ∃ μ > 0, ∀ (l d e T W : ℝ), 0 ≤ l →
      ∀ (G Gt Gr Gz Grr Gzz b c : ℝ × (ℝ × ℝ) → ℝ)
        (A A' β F : ℝ → ℝ),
      Continuous G → Continuous Gt → Continuous Grr → Continuous Gzz →
      Continuous A' → (∀ t, HasDerivAt A (A' t) t) →
      (∀ t q, HasDerivAt (fun j => G (j,q)) (Gt (t,q)) t) →
      (∀ t r z, HasDerivAt (fun y => G (t,(y,z))) (Gr (t,(r,z))) r) →
      (∀ t r z, HasDerivAt (fun y => Gr (t,(y,z))) (Grr (t,(r,z))) r) →
      (∀ t r z, HasDerivAt (fun y => G (t,(r,y))) (Gz (t,(r,z))) z) →
      (∀ t r z, HasDerivAt (fun y => Gz (t,(r,y))) (Gzz (t,(r,z))) z) →
      (∀ t ∈ Icc 0 T, 0 < A t ∧ 0 ≤ β t ∧ 0 ≤ F t ∧
        F t ≤ A' t + (μ - β t) * A t) →
      (∀ t ∈ Ioc 0 T, ∀ q ∈ Ioo l u ×ˢ Ioo d e,
        -M - β t * q.1 ≤ b (t,q) ∧
        Gt (t,q) + b (t,q)*Gr (t,q) + c (t,q)*Gz (t,q)
          - ν*(Grr (t,q) + Gzz (t,q)) ≤ F t) →
      (∀ q ∈ Icc l u ×ˢ Icc d e, G (0,q) ≤ W + A 0) →
      (∀ t ∈ Icc 0 T, ∀ q ∈ Icc l u ×ˢ Icc d e,
        q ∉ Ioo l u ×ˢ Ioo d e → G (t,q) ≤ W) →
      ∀ t ∈ Icc 0 T, ∀ q ∈ Icc l u ×ˢ Icc d e, G (t,q) ≤ W + 2*A t := by
  have jet {g g₁ g₂ : ℝ → ℝ} {L U s : ℝ} (hs : s ∈ Ioo L U)
      (h₁ : ∀ y, HasDerivAt g (g₁ y) y)
      (h₂ : ∀ y, HasDerivAt g₁ (g₂ y) y) (hc : Continuous g₂)
      (hm : ∀ y ∈ Icc L U, g y ≤ g s) :
      g₁ s = 0 ∧ g₂ s ≤ 0 := by
    have hloc : IsLocalMax g s := by
      change ∀ᶠ y in 𝓝 s, g y ≤ g s
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with y hy
      exact hm y ⟨hy.1.le, hy.2.le⟩
    have hzero := hloc.hasDerivAt_eq_zero (h₁ s)
    refine ⟨hzero, le_of_not_gt fun hpos => ?_⟩
    have hn : {y : ℝ | 0 < g₂ y} ∈ 𝓝 s :=
      (isOpen_lt continuous_const hc).mem_nhds hpos
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    let v := min U (s + ε/2)
    have hsv : s < v := lt_min hs.2 (by linarith)
    have hvU : v ≤ U := min_le_left _ _
    have hvε : v ≤ s + ε/2 := min_le_right _ _
    obtain ⟨y, hy, hys⟩ := exists_deriv_eq_slope g hsv
      (fun z _ => (h₁ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₁ z).differentiableAt.differentiableWithinAt)
    rw [(h₁ y).deriv] at hys
    have hyle : g₁ y ≤ 0 := hys.trans_le (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (hm v ⟨hs.1.le.trans hsv.le, hvU⟩)) (sub_nonneg.mpr hsv.le))
    obtain ⟨z, hz, hzs⟩ := exists_deriv_eq_slope g₁ hy.1
      (fun z _ => (h₂ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₂ z).differentiableAt.differentiableWithinAt)
    rw [(h₂ z).deriv, hzero, sub_zero] at hzs
    have hzb : z ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
      linarith [hz.2, hy.2]
    exact (not_lt_of_ge (hzs.trans_le
      (div_nonpos_of_nonpos_of_nonneg hyle (sub_nonneg.mpr hy.1.le)))) (hball hzb)

  have leftJet {g g₁ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
      (h₁ : ∀ y, HasDerivAt g (g₁ y) y) (hc : Continuous g₁)
      (hm : ∀ y ∈ Icc 0 s, g y ≤ g s) : 0 ≤ g₁ s := by
    by_contra! hneg
    have hn : {y : ℝ | g₁ y < 0} ∈ 𝓝 s :=
      (isOpen_lt hc continuous_const).mem_nhds hneg
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hn
    let v := max 0 (s - ε/2)
    have hv : v < s := max_lt hs (by linarith)
    have hv₀ : 0 ≤ v := le_max_left _ _
    have hvε : s - ε/2 ≤ v := le_max_right _ _
    obtain ⟨y, hy, hys⟩ := exists_deriv_eq_slope g hv
      (fun z _ => (h₁ z).continuousAt.continuousWithinAt)
      (fun z _ => (h₁ z).differentiableAt.differentiableWithinAt)
    rw [(h₁ y).deriv] at hys
    have hyb : y ∈ Metric.ball s ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hy.2)]
      linarith [hy.1]
    have hlt : g₁ y < 0 := hball hyb
    rw [hys] at hlt
    exact (not_lt_of_ge (div_nonneg (sub_nonneg.mpr (hm v ⟨hv₀,hv.le⟩))
      (sub_nonneg.mpr hv.le))) hlt

  let K := (M+1)/ν
  have hK : 0 < K := div_pos (by linarith) hν
  have hνK : ν*K = M+1 := by dsimp [K]; field_simp [hν.ne'] <;> ring
  let E : ℝ → ℝ := fun r => Real.exp (-(K*r))
  let Φ : ℝ → ℝ := fun r => 2 - E r
  have hEpos (r : ℝ) : 0 < E r := Real.exp_pos _
  have hE₁ (r : ℝ) : HasDerivAt E (-K * E r) r := by
    have hlin : HasDerivAt (fun y : ℝ => -(K*y)) (-K) r := by
      simpa using (((hasDerivAt_id r).const_mul K).neg)
    have hd := (Real.hasDerivAt_exp (-(K*r))).comp r hlin
    convert hd using 1 <;> first | rfl | dsimp [E, Function.comp_def] <;> ring
  have hΦ₁ (r : ℝ) : HasDerivAt Φ (K*E r) r := by
    convert (hasDerivAt_const r (2 : ℝ)).sub (hE₁ r) using 1 <;> first | rfl | ring
  have hΦ₂ (r : ℝ) : HasDerivAt (fun y => K*E y) (-(K*K*E r)) r := by
    convert (hE₁ r).const_mul K using 1 <;> first | rfl | ring
  have hEC : Continuous E := continuous_iff_continuousAt.mpr fun r => (hE₁ r).continuousAt
  have hΦC : Continuous Φ := continuous_iff_continuousAt.mpr fun r => (hΦ₁ r).continuousAt
  have hΦ (r : ℝ) (hr : 0 ≤ r) : 1 ≤ Φ r ∧ Φ r ≤ 2 := by
    have hle : E r ≤ 1 := calc
      E r ≤ Real.exp 0 := Real.exp_le_exp.mpr (neg_nonpos.mpr (mul_nonneg hK.le hr))
      _ = 1 := Real.exp_zero
    dsimp only [Φ]
    constructor <;> linarith [hEpos r]
  have hrΦ (r : ℝ) (hr : 0 ≤ r) : r*(K*E r) ≤ Φ r := by
    have hlin : K*r ≤ Real.exp (K*r) := by linarith only [Real.add_one_le_exp (K*r)]
    have heq : Real.exp (K*r)*E r = 1 := by
      dsimp only [E]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith only [mul_le_mul_of_nonneg_right hlin (hEpos r).le, heq, (hΦ r hr).1]
  let μ := K*E u/4
  have hμ : 0 < μ := div_pos (mul_pos hK (hEpos _)) (by norm_num)
  have hμ4 : 4*μ = K*E u := by dsimp only [μ]; ring
  refine ⟨μ, hμ, ?_⟩
  intro l d e T W hl G Gt Gr Gz Grr Gzz b c A A' β F hG hGt hGrr hGzz hA'C hA'
    htime hr₁ hr₂ hz₁ hz₂ hdata hbalance hinit hwall t ht y hy
  let R := Icc l u ×ˢ Icc d e
  let D : ℝ × (ℝ × ℝ) → ℝ := fun p => G p - W - A p.1 * Φ p.2.1
  have hAC : Continuous A := continuous_iff_continuousAt.mpr fun j => (hA' j).continuousAt
  have hDC : Continuous D := by dsimp only [D]; fun_prop
  by_contra! hfail
  have hpos₀ : 0 < D (t,y) := by
    change 0 < G (t,y) - W - A t * Φ y.1
    nlinarith only [hfail, mul_le_mul_of_nonneg_left (hΦ y.1 (hl.trans hy.1.1)).2
      (hdata t ht).1.le]
  have hcomp : IsCompact (Icc 0 T ×ˢ R) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hne : (Icc 0 T ×ˢ R).Nonempty := ⟨(t,y), ht, hy⟩
  obtain ⟨⟨s,q⟩, hsq, hm⟩ := hcomp.exists_isMaxOn hne hDC.continuousOn
  have hmax (j : ℝ) (hj : j ∈ Icc 0 T) (p : ℝ × ℝ) (hp : p ∈ R) :
      D (j,p) ≤ D (s,q) := hm (show (j,p) ∈ Icc 0 T ×ˢ R from ⟨hj,hp⟩)
  have hpos := hpos₀.trans_le (hmax t ht y hy)
  have hP := hΦ q.1 (hl.trans hsq.2.1.1)
  have hs₀ : 0 < s := by
    by_contra! hn
    have heq : s = 0 := le_antisymm hn hsq.1.1
    subst s
    change 0 < G (0,q) - W - A 0 * Φ q.1 at hpos
    nlinarith only [hpos, hinit q hsq.2, mul_le_mul_of_nonneg_left hP.1 (hdata 0 hsq.1).1.le]
  have hD := hdata s hsq.1
  have hq : q ∈ Ioo l u ×ˢ Ioo d e := by
    by_contra hn
    change 0 < G (s,q) - W - A s * Φ q.1 at hpos
    linarith only [hpos, hwall s hsq.1 q hsq.2 hn,
      mul_nonneg hD.1.le (zero_le_one.trans hP.1)]
  have hdt : 0 ≤ Gt (s,q) - A' s * Φ q.1 := by
    apply leftJet (g := fun j => D (j,q)) (g₁ := fun j => Gt (j,q) - A' j * Φ q.1) hs₀
    · intro j
      exact ((htime j q).sub_const W).sub ((hA' j).mul_const (Φ q.1))
    · fun_prop
    · intro j hj
      exact hmax j ⟨hj.1,hj.2.trans hsq.1.2⟩ q hsq.2
  have hrad : Gr (s,q) - A s*(K*E q.1) = 0 ∧
      Grr (s,q) - A s*(-(K*K*E q.1)) ≤ 0 := by
    apply jet (g := fun y => D (s,(y,q.2)))
      (g₁ := fun y => Gr (s,(y,q.2)) - A s*(K*E y))
      (g₂ := fun y => Grr (s,(y,q.2)) - A s*(-(K*K*E y))) hq.1
    · intro y
      exact ((hr₁ s y q.2).sub_const W).sub ((hΦ₁ y).const_mul (A s))
    · intro y
      exact (hr₂ s y q.2).sub ((hΦ₂ y).const_mul (A s))
    · fun_prop
    · intro y hy
      exact hmax s hsq.1 (y,q.2) ⟨hy,hsq.2.2⟩
  have hax : Gz (s,q) = 0 ∧ Gzz (s,q) ≤ 0 := by
    apply jet (g := fun y => D (s,(q.1,y)))
      (g₁ := fun y => Gz (s,(q.1,y))) (g₂ := fun y => Gzz (s,(q.1,y))) hq.2
    · intro y
      exact ((hz₁ s q.1 y).sub_const W).sub_const (A s * Φ q.1)
    · intro y
      exact hz₂ s q.1 y
    · fun_prop
    · intro y hy
      exact hmax s hsq.1 (q.1,y) ⟨hsq.2.1,hy⟩
  obtain ⟨hb, hpde⟩ := hbalance s ⟨hs₀,hsq.1.2⟩ q hq
  have hElow : E u ≤ E q.1 :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hsq.2.1.2 hK.le))
  have hlin : (μ - β s)*Φ q.1 <
      b (s,q)*(K*E q.1) - ν*(-(K*K*E q.1)) := by
    have heq : ν*K*(K*E q.1) = (M+1)*(K*E q.1) := by rw [hνK]
    nlinarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hK.le (hEpos _).le),
      mul_le_mul_of_nonneg_left (hrΦ q.1 (hl.trans hsq.2.1.1)) hD.2.1,
      mul_le_mul_of_nonneg_left hElow hK.le, heq, hμ4, hμ,
      mul_le_mul_of_nonneg_left hP.2 hμ.le]
  have hsec : Grr (s,q) + Gzz (s,q) ≤ A s*(-(K*K*E q.1)) := by
    linarith only [hrad.2,hax.2]
  rw [sub_eq_zero.mp hrad.1, hax.1, mul_zero, add_zero] at hpde
  nlinarith only [hpde, hdt, mul_le_mul_of_nonneg_left hsec hν.le,
    mul_lt_mul_of_pos_left hlin hD.1,
    mul_le_mul_of_nonneg_right hD.2.2.2 (zero_le_one.trans hP.1),
    mul_le_mul_of_nonneg_left hP.1 hD.2.2.1]



end Problem
