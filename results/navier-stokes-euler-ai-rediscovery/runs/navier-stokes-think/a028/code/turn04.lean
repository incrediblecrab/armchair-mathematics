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

open Filter
open scoped Topology BigOperators

/-- A trial linearization can have a bounded right inverse even when its
global defect is large. It suffices that on each time slab the defect costs
at most `1/4` on the current prefix and `C` on the preceding prefix.
The correction is proportional to the defect on the specific input. -/
theorem trial_right_inverse_of_slab_bounds
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [Nontrivial Y]
    (L : X →L[ℝ] Y) (T : Y →L[ℝ] X) (D : Y →L[ℝ] Y)
    (hLT : ∀ y, L (T y) = y - D y)
    (N : ℕ) (p : ℕ → Y → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hle : ∀ j ≤ N, ∀ y, p j y ≤ ‖y‖)
    (hend : ∀ y, ‖y‖ ≤ p N y)
    (hz : ∀ y, p 0 (D y) ≤ p 0 y / 4)
    (hs : ∀ j < N, ∀ y, p (j + 1) (D y) ≤ p (j + 1) y / 4 + C * p j y) :
    ∃ S : Y →L[ℝ] X, (∀ y, L (S y) = y) ∧
      ∀ y, ‖S y - T y‖ ≤ 2 * ‖T‖ * (max 1 (4 * C)) ^ N * ‖D y‖ := by
  let A : ℝ := max 1 (4 * C)
  have hA : 1 ≤ A := le_max_left _ _
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hCA : 4 * C ≤ A := le_max_right _ _
  have hAp (j : ℕ) : 1 ≤ A ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      simpa only [one_mul] using
        mul_le_mul ih hA (by norm_num : (0 : ℝ) ≤ 1) (pow_nonneg hA₀ j)
  have hp (n : ℕ) : ∀ j ≤ N, ∀ y : Y,
      p j ((D ^ n) y) ≤ A ^ j * ((1 / 2 : ℝ) ^ n * ‖y‖) := by
    induction n with
    | zero =>
      intro j hj y
      simp only [pow_zero, one_mul]
      change p j y ≤ A ^ j * ‖y‖
      exact (hle j hj y).trans (by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right (hAp j) (norm_nonneg y))
    | succ n ih =>
      intro j hj y
      rw [pow_succ' D n]
      change p j (D ((D ^ n) y)) ≤ _
      let b : ℝ := (1 / 2 : ℝ) ^ n * ‖y‖
      have hb : 0 ≤ b := by dsimp [b]; positivity
      have hnext : (1 / 2 : ℝ) ^ (n + 1) * ‖y‖ = b / 2 := by
        dsimp only [b]
        rw [pow_succ]
        ring
      rw [hnext]
      cases j with
      | zero =>
        have hi : p 0 ((D ^ n) y) ≤ A ^ 0 * b := ih 0 hj y
        simp only [pow_zero, one_mul] at hi ⊢
        linarith only [hz ((D ^ n) y), hi, hb]
      | succ j =>
        have hj' : j < N := by omega
        have hi : p (j + 1) ((D ^ n) y) ≤ A ^ (j + 1) * b := ih (j + 1) hj y
        have hlo : p j ((D ^ n) y) ≤ A ^ j * b := ih j hj'.le y
        have hc₁ := mul_le_mul_of_nonneg_left hlo hC
        have hc₂ := mul_le_mul_of_nonneg_right hCA (mul_nonneg (pow_nonneg hA₀ j) hb)
        rw [pow_succ A j] at hi ⊢
        nlinarith only [hs j hj' ((D ^ n) y), hi, hc₁, hc₂]
  have hop (n : ℕ) : ‖D ^ n‖ ≤ A ^ N * (1 / 2 : ℝ) ^ n := by
    apply (D ^ n).opNorm_le_bound (by positivity)
    intro y
    simpa only [mul_assoc] using (hend ((D ^ n) y)).trans (hp n N le_rfl y)
  have hgeo : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
    convert hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) using 1 <;> norm_num
  have hg : HasSum (fun n : ℕ => A ^ N * (1 / 2 : ℝ) ^ n) (A ^ N * 2) :=
    hgeo.mul_left _
  have hsum : Summable (fun n : ℕ => D ^ n) :=
    Summable.of_norm_bounded _ hg.summable hop
  let G (m : ℕ) : Y →L[ℝ] Y := ∑ k ∈ Finset.range m, D ^ k
  let Q : Y →L[ℝ] Y := ∑' n : ℕ, D ^ n
  have hq : Tendsto G atTop (𝓝 Q) := hsum.hasSum.tendsto_sum_nat
  have hQnorm : ‖Q‖ ≤ A ^ N * 2 := by
    apply le_of_tendsto_of_tendsto hq.norm hg.tendsto_sum_nat
    refine Eventually.of_forall fun m => ?_
    change ‖∑ k ∈ Finset.range m, D ^ k‖ ≤
      ∑ k ∈ Finset.range m, A ^ N * (1 / 2 : ℝ) ^ k
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hop k)
  have htel (m : ℕ) : ((1 : Y →L[ℝ] Y) - D) * G m = 1 - D ^ m := by
    induction m with
    | zero => simp [G]
    | succ m ih =>
      have hG : G (m + 1) = G m + D ^ m := Finset.sum_range_succ _ _
      rw [hG, mul_add, ih, sub_mul, one_mul, pow_succ' D m]
      abel
  have hDQ : ((1 : Y →L[ℝ] Y) - D) * Q = 1 := by
    have hc : Tendsto (fun _ : ℕ => (1 : Y →L[ℝ] Y)) atTop (𝓝 1) := tendsto_const_nhds
    have hlim : Tendsto (fun m : ℕ => (1 : Y →L[ℝ] Y) - D ^ m) atTop (𝓝 1) := by
      simpa only [sub_zero] using hc.sub hsum.tendsto_atTop_zero
    have ht : Tendsto (fun m => ((1 : Y →L[ℝ] Y) - D) * G m) atTop
        (𝓝 (((1 : Y →L[ℝ] Y) - D) * Q)) := tendsto_const_nhds.mul hq
    exact tendsto_nhds_unique ht (by simpa only [htel] using hlim)
  have hid (y : Y) : Q y - D (Q y) = y := DFunLike.congr_fun hDQ y
  refine ⟨T + T.comp (Q.comp D), ?_, ?_⟩
  · intro y
    change L (T y + T (Q (D y))) = y
    rw [map_add, hLT y, hLT (Q (D y)), hid (D y)]
    abel
  · intro y
    change ‖T y + T (Q (D y)) - T y‖ ≤ 2 * ‖T‖ * A ^ N * ‖D y‖
    rw [show T y + T (Q (D y)) - T y = T (Q (D y)) by abel]
    calc
      _ ≤ ‖T‖ * ‖Q (D y)‖ := T.le_opNorm _
      _ ≤ ‖T‖ * ((A ^ N * 2) * ‖D y‖) :=
        mul_le_mul_of_nonneg_left
          ((Q.le_opNorm _).trans (mul_le_mul_of_nonneg_right hQnorm (norm_nonneg _)))
          (norm_nonneg T)
      _ = _ := by ring



end Problem
