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

/-- The unforced scalar energy and enstrophy inequalities permit finite-time
unbounded enstrophy exactly when `2 * ν ≤ κ * e * x`. In the forward direction
both inequalities hold with equality and `T = 1 / (2 * κ * x^2)`.
The witnesses are scalar functions, not Navier–Stokes solutions. -/
set_option maxHeartbeats 2000000 in
theorem sharp_unforced_scalar_enstrophy_threshold
    {ν κ e x : ℝ} (hν : 0 < ν) (hκ : 0 < κ) (hx : 0 < x) :
    2 * ν ≤ κ * e * x ↔
      ∃ (T : ℝ) (E X : ℝ → ℝ), 0 < T ∧ E 0 = e ∧ X 0 = x ∧
        ContinuousOn E (Ico 0 T) ∧ ContinuousOn X (Ico 0 T) ∧
        (∀ t ∈ Ico 0 T, 0 ≤ E t ∧ 0 ≤ X t) ∧
        (∀ t ∈ Ioo 0 T,
          DifferentiableAt ℝ E t ∧ DifferentiableAt ℝ X t ∧
          deriv E t + 2 * ν * X t ≤ 0 ∧ deriv X t ≤ κ * (X t)^3) ∧
        ∀ M : ℝ, ∃ t ∈ Ico 0 T, M < X t := by
  constructor
  · intro hlarge
    let c := 2 * κ * x^2
    let k := 2 * ν / (κ * x)
    let T := 1 / c
    let q : ℝ → ℝ := fun t => Real.sqrt (1 - c*t)
    let E : ℝ → ℝ := fun t => e - k + k * q t
    let X : ℝ → ℝ := fun t => x / q t
    have hc : 0 < c := by dsimp only [c]; positivity
    have hk : 0 < k := div_pos (by positivity) (mul_pos hκ hx)
    have hke : k ≤ e :=
      (div_le_iff₀ (mul_pos hκ hx)).2 (by linarith only [hlarge])
    have hrad {t : ℝ} (ht : t < T) : 0 < 1 - c*t := by
      have hh : t*c < 1 := (lt_div_iff₀ hc).1 ht
      linarith only [hh]
    have hq {t : ℝ} (ht : t < T) : 0 < q t := Real.sqrt_pos.2 (hrad ht)
    have hqd (t : ℝ) (ht : t < T) : HasDerivAt q (-c / (2 * q t)) t := by
      have h := (hasDerivAt_const t (1 : ℝ)).sub
        ((hasDerivAt_const t c).mul (hasDerivAt_id t))
      change HasDerivAt (fun r : ℝ => 1 - c*r) _ t at h
      have hd : HasDerivAt (fun r : ℝ => 1 - c*r) (-c) t := by simpa using h
      exact hd.sqrt (hrad ht).ne'
    have hdE (t : ℝ) (ht : t < T) : HasDerivAt E (-(2 * ν * X t)) t := by
      have h := (hasDerivAt_const t (e-k)).add
        ((hasDerivAt_const t k).mul (hqd t ht))
      change HasDerivAt E _ t at h
      convert h using 1 <;> dsimp only [X, k, c] <;>
        field_simp [hκ.ne', hx.ne', (hq ht).ne'] <;> ring
    have hdX (t : ℝ) (ht : t < T) : HasDerivAt X (κ * (X t)^3) t := by
      have h := (hasDerivAt_const t x).div (hqd t ht) (hq ht).ne'
      change HasDerivAt X _ t at h
      convert h using 1 <;> dsimp only [X, c] <;>
        field_simp [(hq ht).ne'] <;> ring
    have hq0 : q 0 = 1 := by simp [q]
    refine ⟨T, E, X, one_div_pos.mpr hc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [E, hq0]
    · simp [X, hq0]
    · exact fun t ht => (hdE t ht.2).continuousAt.continuousWithinAt
    · exact fun t ht => (hdX t ht.2).continuousAt.continuousWithinAt
    · intro t ht
      exact ⟨add_nonneg (sub_nonneg.mpr hke) (mul_nonneg hk.le (hq ht.2).le),
        (div_pos hx (hq ht.2)).le⟩
    · intro t ht
      refine ⟨(hdE t ht.2).differentiableAt, (hdX t ht.2).differentiableAt,
        ?_, (hdX t ht.2).deriv.le⟩
      linarith only [(hdE t ht.2).deriv]
    · intro M
      let z := x + |M| + 1
      have hz : 0 < z := by dsimp only [z]; linarith only [abs_nonneg M, hx]
      have hxz : x < z := by dsimp only [z]; linarith only [abs_nonneg M]
      have hMz : M < z := by dsimp only [z]; linarith only [le_abs_self M, hx]
      let s := x / z
      have hs : 0 < s := div_pos hx hz
      have hslt : s < 1 := (div_lt_iff₀ hz).2 (by simpa only [one_mul] using hxz)
      have hs2 : s^2 ≤ 1 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hslt.le) (add_nonneg zero_le_one hs.le)]
      let t := (1 - s^2) / c
      have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hs2) hc.le
      have ht : t < T := div_lt_div_of_pos_right (sub_lt_self 1 (pow_pos hs 2)) hc
      have hid : 1 - c*t = s^2 := by dsimp only [t]; field_simp [hc.ne'] <;> ring
      have hqt : q t = s := by
        change Real.sqrt (1 - c*t) = s
        rw [hid, Real.sqrt_sq hs.le]
      have hval : X t = z := by
        change x / q t = z
        rw [hqt]
        dsimp only [s]
        field_simp [hx.ne', hz.ne'] <;> ring
      exact ⟨t, ⟨ht0, ht⟩, hval.symm ▸ hMz⟩
  · rintro ⟨T, E, X, hT, hE0, hX0, hcE, hcX, hn, hode, hpeak⟩
    by_contra! hsmall
    have he0 : 0 ≤ e := by
      simpa only [hE0] using (hn 0 ⟨le_rfl, hT⟩).1
    have hden : 0 < κ*e + 1 := by linarith only [mul_nonneg hκ.le he0]
    let ε := (2*ν - κ*e*x) / (κ*e + 1)
    have hε : 0 < ε := div_pos (sub_pos.mpr hsmall) hden
    have hεeq : ε * (κ*e + 1) = 2*ν - κ*e*x := by
      dsimp only [ε]
      field_simp [hden.ne']
    have hsm : κ*e*(x+ε) < 2*ν := by linarith only [hεeq, hε]
    let Y : ℝ → ℝ := fun t => X t + ε
    have hY (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < Y t :=
      add_pos_of_nonneg_of_pos (hn t ht).2 hε
    let k := κ / (2*ν)
    have hk : 0 ≤ k := div_nonneg hκ.le (by positivity)
    let J : ℝ → ℝ := fun t => 1 / Y t - k * E t
    have hj0 : 0 < J 0 := by
      change 0 < 1 / (X 0 + ε) - κ / (2*ν) * E 0
      rw [hX0, hE0]
      apply sub_pos.mpr
      apply (lt_div_iff₀ (add_pos hx hε)).2
      calc
        κ / (2*ν) * e * (x+ε) = κ*e*(x+ε) / (2*ν) := by ring
        _ < 1 := (div_lt_iff₀ (by positivity : 0 < 2*ν)).2
          (by simpa only [one_mul] using hsm)
    obtain ⟨t, ht, hbad⟩ := hpeak (1 / J 0)
    have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs => ⟨hs.1, hs.2.trans_lt ht.2⟩
    have hcY : ContinuousOn Y (Icc 0 t) := (hcX.mono hsub).add continuousOn_const
    have hcJ : ContinuousOn J (Icc 0 t) :=
      (continuousOn_const.div hcY (fun s hs => (hY s (hsub hs)).ne')).sub
        (continuousOn_const.mul (hcE.mono hsub))
    have hdJ (s : ℝ) (hs : s ∈ Ioo 0 t) :
        ∃ d : ℝ, HasDerivAt J d s ∧ 0 ≤ d := by
      have hsT : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hsC : s ∈ Ico 0 T := ⟨hs.1.le, hsT.2⟩
      obtain ⟨he, hxd, hde, hdx⟩ := hode s hsT
      have hy : HasDerivAt Y (deriv X s) s := by
        have hh := hxd.hasDerivAt.add (hasDerivAt_const s ε)
        change HasDerivAt Y (deriv X s + 0) s at hh
        simpa only [add_zero] using hh
      have hxy : X s ≤ Y s := le_add_of_nonneg_right hε.le
      have hsq := pow_le_pow_left₀ (hn s hsC).2 hxy 2
      have hinv : -(κ * X s) ≤ -deriv X s / (Y s)^2 := by
        apply (le_div_iff₀ (pow_pos (hY s hsC) 2)).2
        linarith only [hdx, mul_le_mul_of_nonneg_left hsq (mul_nonneg hκ.le (hn s hsC).2)]
      have he' : deriv E s ≤ -(2 * ν * X s) := by linarith only [hde]
      have hcancel : k * -(2 * ν * X s) = -(κ * X s) := by
        dsimp only [k]
        field_simp [hν.ne'] <;> ring
      have hm := mul_le_mul_of_nonneg_left he' hk
      rw [hcancel] at hm
      have hh := ((hasDerivAt_const s (1 : ℝ)).div hy (hY s hsC).ne').sub
        ((hasDerivAt_const s k).mul he.hasDerivAt)
      change HasDerivAt J _ s at hh
      refine ⟨_, hh, ?_⟩
      simpa only [zero_mul, mul_zero, one_mul, mul_one, zero_sub, zero_add, add_zero]
        using sub_nonneg.mpr (hm.trans hinv)
    have hmono : MonotoneOn J (Icc 0 t) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hcJ
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, hd, _⟩ := hdJ s hs
        exact hd.differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        obtain ⟨d, hd, hd0⟩ := hdJ s hs
        rwa [hd.deriv]
    have hJle : J 0 ≤ 1 / Y t :=
      (hmono ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1).trans
        (sub_le_self _ (mul_nonneg hk (hn t ht).1))
    have hupper : Y t ≤ 1 / J 0 := (le_div_iff₀ hj0).2 (by
      linarith only [(le_div_iff₀ (hY t ht)).1 hJle])
    exact (not_lt_of_ge ((le_add_of_nonneg_right hε.le : X t ≤ Y t).trans hupper)) hbad



end Problem
