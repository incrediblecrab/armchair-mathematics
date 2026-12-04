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
open scoped Topology

/-- For the projected mild equation `u = d + B u u`, a right inverse of the
linearization at a trial `w` gives an existence certificate in a closed ball.
The non-strict budget suffices even at `2 * K * R = 1`, where the usual
strict contraction argument does not apply. -/
theorem mild_solution_of_closed_ball_budget
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    (B : X →L[ℝ] X →L[ℝ] X) (d w : X) (S : X →L[ℝ] X)
    (hright : ∀ y, S y - B w (S y) - B (S y) w = y)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hop : ∀ x y, ‖S (B x y)‖ ≤ K * ‖x‖ * ‖y‖)
    (hbudget : ‖S (d + B w w - w)‖ + K * R ^ 2 ≤ R) :
    ∃ u : X, u = d + B u u ∧ ‖u - w‖ ≤ R := by
  let r : X := d + B w w - w
  let z : X := S r
  let e : ℕ → X := Nat.rec (0 : X) (fun _ x => z + S (B x x))
  let s : ℕ → ℝ := Nat.rec (0 : ℝ) (fun _ a => ‖z‖ + K * a ^ 2)
  have heb (n : ℕ) : ‖e n‖ ≤ s n := by
    induction n with
    | zero => simp [e, s]
    | succ n ih =>
      change ‖z + S (B (e n) (e n))‖ ≤ ‖z‖ + K * (s n) ^ 2
      calc
        _ ≤ ‖z‖ + ‖S (B (e n) (e n))‖ := norm_add_le _ _
        _ ≤ ‖z‖ + K * ‖e n‖ * ‖e n‖ := add_le_add_left (hop _ _) _
        _ ≤ ‖z‖ + K * (s n) ^ 2 := by
          simpa only [pow_two, mul_assoc] using
            add_le_add_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg (e n)) ih 2) hK) ‖z‖
  have hsR (n : ℕ) : s n ≤ R := by
    induction n with
    | zero => exact hR
    | succ n ih =>
      change ‖z‖ + K * (s n) ^ 2 ≤ R
      exact (add_le_add_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ ((norm_nonneg (e n)).trans (heb n)) ih 2) hK) ‖z‖).trans hbudget
  have hdiag (x y : X) :
      ‖S (B x x) - S (B y y)‖ ≤ K * ‖x - y‖ * (‖x‖ + ‖y‖) := by
    have hsplit : S (B x x) - S (B y y) =
        S (B (x - y) x) + S (B y (x - y)) := by
      simp only [map_sub, ContinuousLinearMap.sub_apply] <;> abel
    rw [hsplit]
    calc
      _ ≤ ‖S (B (x - y) x)‖ + ‖S (B y (x - y))‖ := norm_add_le _ _
      _ ≤ K * ‖x - y‖ * ‖x‖ + K * ‖y‖ * ‖x - y‖ := add_le_add (hop _ _) (hop _ _)
      _ = _ := by ring
  -- Scalar Picard increments dominate the vector increments, not just their norms at zero.
  have hinc (i : ℕ) : ∀ j : ℕ, i ≤ j → ‖e j - e i‖ ≤ s j - s i := by
    induction i with
    | zero =>
      intro j _
      change ‖e j - 0‖ ≤ s j - 0
      simpa only [sub_zero] using heb j
    | succ i ih =>
      intro j hij
      cases j with
      | zero => omega
      | succ j =>
        have hji := ih j (Nat.le_of_succ_le_succ hij)
        calc
          ‖e (j + 1) - e (i + 1)‖ =
              ‖S (B (e j) (e j)) - S (B (e i) (e i))‖ := by
            apply congrArg (fun x : X => ‖x‖)
            change z + S (B (e j) (e j)) - (z + S (B (e i) (e i))) = _
            abel
          _ ≤ K * ‖e j - e i‖ * (‖e j‖ + ‖e i‖) := hdiag _ _
          _ ≤ K * (s j - s i) * (s j + s i) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hji hK) (add_le_add (heb j) (heb i))
              (add_nonneg (norm_nonneg _) (norm_nonneg _))
              (mul_nonneg hK ((norm_nonneg (e j - e i)).trans hji))
          _ = s (j + 1) - s (i + 1) := by
            change K * (s j - s i) * (s j + s i) =
              (‖z‖ + K * (s j) ^ 2) - (‖z‖ + K * (s i) ^ 2)
            ring
  have hmon : Monotone s := by
    intro i j hij
    exact sub_nonneg.mp ((norm_nonneg _).trans (hinc i j hij))
  have hdist (i j : ℕ) : dist (e i) (e j) ≤ dist (s i) (s j) := by
    rcases le_total j i with h | h
    · simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmon h))]
        using hinc j i h
    · rw [dist_comm (e i) (e j), dist_comm (s i) (s j)]
      simpa only [dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hmon h))]
        using hinc i j h
  have hbdd : BddAbove (Set.range s) := by
    refine ⟨R, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hsR n
  have hsc : Tendsto s atTop (𝓝 (⨆ n, s n)) := by
    first
    | exact tendsto_atTop_ciSup hmon hbdd
    | exact tendsto_atTop_ciSup hbdd hmon
  have hce : CauchySeq e := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsc.cauchySeq ε hε
    refine ⟨N, ?_⟩
    intros
    apply lt_of_le_of_lt (hdist _ _)
    apply hN <;> assumption
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hce
  have hshift : Tendsto (fun n : ℕ => n + 1) atTop atTop :=
    tendsto_atTop.2 fun N => eventually_atTop.2 ⟨N, fun n hn => hn.trans (Nat.le_succ n)⟩
  have hcont : Continuous (fun x : X => z + S (B x x)) := by
    first
    | exact continuous_const.add (S.continuous.comp (B.continuous.clm_apply continuous_id))
    | fun_prop
  have h₁ : Tendsto (fun n : ℕ => e (n + 1)) atTop (𝓝 q) := hq.comp hshift
  have h₂ : Tendsto (fun n : ℕ => e (n + 1)) atTop (𝓝 (z + S (B q q))) :=
    (hcont.tendsto q).comp hq
  have hfix := tendsto_nhds_unique h₁ h₂
  have hqR : ‖q‖ ≤ R :=
    le_of_tendsto hq.norm (Eventually.of_forall fun n => (heb n).trans (hsR n))
  have hSq : S (r + B q q) = q := by
    rw [map_add]
    exact hfix.symm
  have hid := hright (r + B q q)
  rw [hSq] at hid
  refine ⟨w + q, ?_, ?_⟩
  · calc
      w + q = w + (q - B w q - B q w) + B w q + B q w := by abel
      _ = d + B (w + q) (w + q) := by
        rw [hid]
        simp only [r, map_add, ContinuousLinearMap.add_apply] <;> abel
  · simpa only [show w + q - w = q by abel] using hqR



end Problem
