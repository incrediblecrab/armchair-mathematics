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

open Filter Set
open scoped Topology

namespace ProfileEnergy

theorem small_power {q : ℝ} (hq : 0 < q) :
    Tendsto (fun s : ℝ => s ^ q) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc : ContinuousAt (fun s : ℝ => s ^ q) 0 :=
    continuousAt_id.rpow_const (Or.inr hq.le)
  have h := hc.continuousWithinAt (s := Ioi (0 : ℝ))
  change Tendsto (fun s : ℝ => s ^ q) (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ q)) at h
  rwa [Real.zero_rpow hq.ne'] at h

theorem power_rigidity {k r L : ℝ} (hL : L ≠ 0)
    (h : Tendsto (fun s : ℝ => k * s ^ r) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    r = 0 ∧ k = L := by
  have hr : r = 0 := by
    rcases lt_trichotomy r 0 with hn | hz | hp
    · have hprod := h.mul (small_power (neg_pos.mpr hn))
      have hc : Tendsto (fun _ : ℝ => k) (𝓝[>] (0 : ℝ)) (𝓝 (L * 0)) := by
        apply hprod.congr'
        filter_upwards [self_mem_nhdsWithin] with s hs
        change k * s ^ r * s ^ (-r) = k
        rw [mul_assoc, ← Real.rpow_add (show 0 < s from hs), add_neg_cancel,
          Real.rpow_zero, mul_one]
      have hk : k = L * 0 := tendsto_nhds_unique tendsto_const_nhds hc
      have hk' : k = 0 := by simpa using hk
      subst k
      have hh : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
        simpa using h
      exact (hL (tendsto_nhds_unique hh tendsto_const_nhds)).elim
    · exact hz
    · have hh : Tendsto (fun s : ℝ => k * s ^ r) (𝓝[>] (0 : ℝ)) (𝓝 (k * 0)) :=
        tendsto_const_nhds.mul (small_power hp)
      exact (hL (by simpa using tendsto_nhds_unique h hh)).elim
  subst r
  have hh : Tendsto (fun _ : ℝ => k) (𝓝[>] (0 : ℝ)) (𝓝 L) := by simpa using h
  exact ⟨rfl, tendsto_nhds_unique tendsto_const_nhds hh⟩

theorem select_rate {a b E D C : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hD : 0 < D)
    (hbal : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(3*b - 2*a)*E * s^(2*b - 1) - 2*D| ≤ C * s^(a + 2*b)) :
    b = 1/2 ∧ a < 3/4 ∧ (3*b - 2*a)*E = 2*D := by
  have herr : Tendsto (fun s : ℝ => C * s ^ (a + 2*b)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul (small_power (show 0 < a + 2*b by linarith))
  have hlo : Tendsto (fun s : ℝ => 2*D - C*s^(a+2*b)) (𝓝[>] (0 : ℝ)) (𝓝 (2*D)) := by
    simpa using (tendsto_const_nhds (x := 2*D)).sub herr
  have hhi : Tendsto (fun s : ℝ => 2*D + C*s^(a+2*b)) (𝓝[>] (0 : ℝ)) (𝓝 (2*D)) := by
    simpa using (tendsto_const_nhds (x := 2*D)).add herr
  have hlim : Tendsto (fun s : ℝ => (3*b-2*a)*E*s^(2*b-1)) (𝓝[>] (0 : ℝ)) (𝓝 (2*D)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    · filter_upwards [hbal] with s hs
      linarith only [(abs_le.mp hs).1]
    · filter_upwards [hbal] with s hs
      linarith only [(abs_le.mp hs).2]
  obtain ⟨hr, hk⟩ := power_rigidity (show 2*D ≠ 0 by positivity) hlim
  have hb' : b = 1/2 := by linarith
  have hpos : 0 < (3*b-2*a)*E := by rw [hk]; positivity
  have hcoef := (mul_pos_iff_of_pos_right hE).mp hpos
  exact ⟨hb', by linarith, hk⟩

theorem normalize_energy_identity {a b E D C : ℝ} {work : ℝ → ℝ}
    (hid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (3*b-2*a)*E*s^(3*b-2*a-1) = 2*D*s^(b-2*a) - 2*work s)
    (hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), |work s| ≤ C*s^(3*b-a)) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ),
      |(3*b-2*a)*E*s^(2*b-1) - 2*D| ≤ (2*C)*s^(a+2*b) := by
  filter_upwards [hid, hw, self_mem_nhdsWithin] with s hi hw' hs'
  have hs : 0 < s := hs'
  have hp (u : ℝ) : s^u * s^(2*a-b) = s^(u+(2*a-b)) :=
    (Real.rpow_add hs _ _).symm
  have hm :
      ((3*b-2*a)*E*s^(3*b-2*a-1))*s^(2*a-b) =
        (2*D*s^(b-2*a) - 2*work s)*s^(2*a-b) :=
    congrArg (fun z : ℝ => z * s^(2*a-b)) hi
  rw [mul_assoc ((3*b-2*a)*E), hp, show 3*b-2*a-1+(2*a-b) = 2*b-1 by ring,
    sub_mul (2*D*s^(b-2*a)) (2*work s), mul_assoc (2*D), hp,
    show b-2*a+(2*a-b) = 0 by ring, Real.rpow_zero, mul_one] at hm
  have hd : (3*b-2*a)*E*s^(2*b-1) - 2*D = -(2*work s*s^(2*a-b)) := by
    linarith only [hm]
  calc
    |(3*b-2*a)*E*s^(2*b-1) - 2*D| = 2 * |work s| * s^(2*a-b) := by
      rw [hd, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
        abs_of_nonneg (Real.rpow_nonneg hs.le _)]
    _ ≤ 2*(C*s^(3*b-a))*s^(2*a-b) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw' (by norm_num))
        (Real.rpow_nonneg hs.le _)
    _ = (2*C)*(s^(3*b-a)*s^(2*a-b)) := by ring
    _ = (2*C)*s^(a+2*b) := by rw [hp, show 3*b-a+(2*a-b) = a+2*b by ring]

theorem restart_lower {a W c : ℝ} (hc : 0 < c)
    (hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ s^(1/2 : ℝ) * (s^(-a)*W)) :
    1/2 ≤ a := by
  by_contra! ha
  have hz : Tendsto (fun s : ℝ => s^((1/2 : ℝ)-a)*W) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (small_power (sub_pos.mpr ha)).mul (tendsto_const_nhds (x := W))
  have hn : c ≤ 0 := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds hz
    filter_upwards [hr, self_mem_nhdsWithin] with s hs hp
    rwa [← mul_assoc, ← Real.rpow_add (show 0 < s from hp), ← sub_eq_add_neg] at hs
  exact hc.not_ge hn

theorem energy_restart_screen {a b E D ν C W c : ℝ} {work : ℝ → ℝ}
    (ha : 0 < a) (hb : 0 < b) (hE : 0 < E) (hD : 0 < D) (hν : 0 < ν)
    (hid : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      (3*b-2*a)*E*s^(3*b-2*a-1) = 2*(ν*D)*s^(b-2*a) - 2*work s)
    (hw : ∀ᶠ s in 𝓝[>] (0 : ℝ), |work s| ≤ C*s^(3*b-a))
    (hc : 0 < c)
    (hr : ∀ᶠ s in 𝓝[>] (0 : ℝ), c ≤ s^(1/2 : ℝ) * (s^(-a)*W)) :
    b = 1/2 ∧ 1/2 ≤ a ∧ a < 3/4 ∧ ν*D = (3/4-a)*E ∧ 4*(ν*D) ≤ E ∧
      (∀ᶠ s in 𝓝[>] (0 : ℝ), work s = 0) := by
  obtain ⟨hb', ha', hk⟩ := select_rate ha hb hE (mul_pos hν hD)
    (normalize_energy_identity hid hw)
  have hlo := restart_lower hc hr
  have hexp : 3*b-2*a-1 = b-2*a := by linarith only [hb']
  have hzero : ∀ᶠ s in 𝓝[>] (0 : ℝ), work s = 0 := by
    filter_upwards [hid] with s hs
    rw [hexp, hk] at hs
    linarith only [hs]
  rw [hb'] at hk
  have hDE : ν*D = (3/4-a)*E := by linarith only [hk]
  refine ⟨hb', hlo, ha', hDE, ?_, hzero⟩
  nlinarith only [hDE, mul_nonneg (sub_nonneg.mpr hlo) hE.le]

private abbrev X := EuclideanSpace ℝ (Fin 3)

theorem uniform_force_bound {f : X → ℝ → X} (hf : AdmissibleForce f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x t, 0 ≤ t → ‖f x t‖ ≤ M := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro x t ht
  have hh : ‖(↿f) (x,t)‖ ≤ C := by simpa using hC x t ht
  exact hh.trans (le_max_left _ _)

end ProfileEnergy



end Problem
