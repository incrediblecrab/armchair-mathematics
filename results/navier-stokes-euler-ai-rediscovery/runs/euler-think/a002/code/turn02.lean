import Mathlib

namespace Problem

open ContDiff Set MeasureTheory

noncomputable
def divR (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (fderiv ℝ v x).trace ℝ (EuclideanSpace ℝ (Fin 3))

structure AdmissibleInit (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop where
  cinf : ContDiff ℝ ∞ u₀
  solenoidal : ∀ x, divR u₀ x = 0
  rapid_decay : ∀ m : ℕ, ∀ K : ℝ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ m u₀ x‖ ≤ C / (1 + ‖x‖) ^ K

structure EulerGlobalSol
    (u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ) : Prop where
  equation : ∀ x, ∀ t ≥ 0,
    derivWithin (v x ·) (Set.Ici 0) t + fderiv ℝ (v · t) x (v x t) =
      -gradient (p · t) x
  incompressible : ∀ x, ∀ t ≥ 0, divR (v · t) x = 0
  init : ∀ x, v x 0 = u₀ x
  v_smooth : ContDiffOn ℝ ∞ (↿v) (Set.univ ×ˢ Set.Ici 0)
  p_smooth : ContDiffOn ℝ ∞ (↿p) (Set.univ ×ˢ Set.Ici 0)
  square_integrable : ∀ t ≥ 0, MemLp (‖v · t‖) 2
  bounded_energy : ∃ E : ℝ, ∀ t ≥ 0, (∫ x : EuclideanSpace ℝ (Fin 3), ‖v x t‖ ^ 2) < E

def P : Prop :=
  ∀ u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
    AdmissibleInit u₀ → ∃ v p, EulerGlobalSol u₀ v p

-- library carried over from euler-v3-r1

-- from e01/library/l00
theorem AdmissibleInit.deriv_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (iteratedFDeriv ℝ m u₀) 2 := by
  have hm : (m : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have hf := ContDiff.continuous_iteratedFDeriv hm h.cinf
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).2
  obtain ⟨C, hC⟩ := h.rapid_decay m 2
  have hw : Integrable (fun x : EuclideanSpace ℝ (Fin 3) =>
      (1 + ‖x‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by norm_num [finrank_euclideanSpace])
  apply (hw.const_mul (C ^ 2)).mono' (hf.norm.pow 2).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  have h₂ : (1 + ‖x‖) ^ (2 : ℝ) = (1 + ‖x‖) ^ (2 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 2
  have h₄ : (1 + ‖x‖) ^ (4 : ℝ) = (1 + ‖x‖) ^ (4 : ℕ) := by
    simpa only [Nat.cast_ofNat] using Real.rpow_natCast (1 + ‖x‖) 4
  have hb := hC x
  rw [h₂] at hb
  change ‖‖iteratedFDeriv ℝ m u₀ x‖ ^ 2‖ ≤ C ^ 2 * (1 + ‖x‖) ^ (-(4 : ℝ))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Real.rpow_neg (by positivity), h₄]
  calc
    ‖iteratedFDeriv ℝ m u₀ x‖ ^ 2 ≤ (C / (1 + ‖x‖) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hb 2
    _ = _ := by rw [div_pow, ← pow_mul, div_eq_mul_inv]

-- from e01/library/l01
theorem AdmissibleInit.deriv_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) (m : ℕ) :
    MemLp (fun x => ‖iteratedFDeriv ℝ m u₀ x‖) 2 :=
  (h.deriv_memLp_two m).norm

-- from e01/library/l02
theorem AdmissibleInit.velocity_norm_memLp_two
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : MemLp (fun x => ‖u₀ x‖) 2 := by
  simpa only [norm_iteratedFDeriv_zero] using h.deriv_norm_memLp_two 0

-- from e01/library/l03
theorem AdmissibleInit.energy_integrable
    {u₀ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : AdmissibleInit u₀) : Integrable (fun x => ‖u₀ x‖ ^ 2) :=
  (memLp_two_iff_integrable_sq h.cinf.continuous.norm.aestronglyMeasurable).1
    h.velocity_norm_memLp_two

open Filter Function Metric
open scoped Topology

theorem integral_eq_zero_of_integrable_weak_divergence
    {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    {J : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hd : Integrable d) (hJ : Integrable J)
    (hweak : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ x, φ x * d x) = -(∫ x, (fderiv ℝ φ x) (J x))) :
    (∫ x, d x) = 0 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let b : ContDiffBump (0 : E) :=
    { rIn := 1
      rOut := 2
      rIn_pos := by norm_num
      rIn_lt_rOut := by norm_num }
  let B : E → ℝ := b
  have hB : ContDiff ℝ ∞ B := b.contDiff
  have hcB : HasCompactSupport B := b.hasCompactSupport
  have hB0 : B 0 = 1 := by
    exact b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le)
  have hB1 (y : E) : ‖B y‖ ≤ 1 := by
    have hn : 0 ≤ b y := by first | exact b.nonneg | exact b.nonneg y
    have hu : b y ≤ 1 := by first | exact b.le_one | exact b.le_one y
    simpa only [B, Real.norm_eq_abs, abs_of_nonneg hn] using hu
  have hDB : Continuous (fderiv ℝ B) := hB.continuous_fderiv (by decide)
  have hcDB : HasCompactSupport (fderiv ℝ B) := by
    first
    | exact hcB.fderiv
    | exact hcB.fderiv ℝ
    | apply (show IsCompact (tsupport B) from hcB).of_isClosed_subset isClosed_closure
      exact?
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ y : E, ‖fderiv ℝ B y‖ ≤ C := by
    first
    | exact hcDB.exists_bound_of_continuous hDB
    | have hK : IsCompact (tsupport (fderiv ℝ B)) := hcDB
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hDB.continuousOn
      refine ⟨max M 0, fun y => ?_⟩
      by_cases hy : y ∈ tsupport (fderiv ℝ B)
      · exact (hM y hy).trans (le_max_left _ _)
      · have hz : fderiv ℝ B y = 0 := by
          by_contra hn
          exact hy (subset_closure (show y ∈ support (fderiv ℝ B) from hn))
        rw [hz, norm_zero]
        exact le_max_right _ _
  let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hδ : Tendsto δ atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0)
    first
    | exact tendsto_one_div_add_atTop_nhds_zero_nat
    | have hc : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      have hden : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
        apply tendsto_atTop.2
        intro a
        filter_upwards [hc.eventually_ge_atTop a] with n hn
        linarith
      simpa only [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  let φ (n : ℕ) (x : E) := B (δ n • x)
  have hφ (n : ℕ) : ContDiff ℝ ∞ (φ n) :=
    hB.comp (show ContDiff ℝ ∞ (fun x : E => δ n • x) by fun_prop)
  have hcφ (n : ℕ) : HasCompactSupport (φ n) := by
    have hK : IsCompact (tsupport B) := hcB
    have hscale : Continuous (fun y : E => (δ n)⁻¹ • y) := by fun_prop
    have hL : IsCompact ((fun y : E => (δ n)⁻¹ • y) '' tsupport B) :=
      hK.image hscale
    change IsCompact (tsupport (φ n))
    refine hL.of_isClosed_subset isClosed_closure (closure_minimal ?_ hL.isClosed)
    intro x hx
    have hx' : δ n • x ∈ support B := hx
    refine ⟨δ n • x, subset_closure hx', ?_⟩
    simp [smul_smul, ne_of_gt (hpos n)]
  have hδx (x : E) : Tendsto (fun n => δ n • x) atTop (𝓝 (0 : E)) := by
    simpa only [zero_smul] using
      hδ.smul (tendsto_const_nhds : Tendsto (fun _ : ℕ => x) atTop (𝓝 x))
  have hlim : Tendsto (fun n => ∫ x : E, φ n x * d x) atTop (𝓝 (∫ x, d x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖d x‖)
    · intro n
      exact (hφ n).continuous.aestronglyMeasurable.mul hd.aestronglyMeasurable
    · exact hd.norm
    · intro n
      apply Filter.Eventually.of_forall
      intro x
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hB1 _)
    · apply Filter.Eventually.of_forall
      intro x
      have ht : Tendsto (fun n => φ n x) atTop (𝓝 (1 : ℝ)) := by
        simpa only [φ, Function.comp_def, hB0] using
          (hB.continuous.tendsto (0 : E)).comp (hδx x)
      simpa only [one_mul] using ht.mul_const (d x)
  have hder (n : ℕ) (x : E) :
      HasFDerivAt (φ n)
        ((fderiv ℝ B (δ n • x)).comp (δ n • ContinuousLinearMap.id ℝ E)) x := by
    have hs : HasFDerivAt (fun y : E => δ n • y) (δ n • ContinuousLinearMap.id ℝ E) x :=
      (δ n • ContinuousLinearMap.id ℝ E).hasFDerivAt
    exact ((hB.differentiable (by decide) (δ n • x)).hasFDerivAt).comp x hs
  have hbound (n : ℕ) :
      ‖∫ x : E, φ n x * d x‖ ≤ δ n * (C * ∫ x, ‖J x‖) := by
    rw [hweak (φ n) (hφ n) (hcφ n), norm_neg]
    calc
      _ ≤ ∫ x : E, (δ n * C) * ‖J x‖ := by
        apply norm_integral_le_of_norm_le (hJ.norm.const_mul (δ n * C))
        apply Filter.Eventually.of_forall
        intro x
        rw [(hder n x).fderiv]
        change ‖(fderiv ℝ B (δ n • x)) (δ n • J x)‖ ≤ _
        calc
          _ ≤ ‖fderiv ℝ B (δ n • x)‖ * ‖δ n • J x‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖δ n • J x‖ := mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
          _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos n)]; ring
      _ = _ := by rw [integral_const_mul, mul_assoc]
  have hright : Tendsto (fun n => δ n * (C * ∫ x, ‖J x‖)) atTop (𝓝 0) := by
    simpa only [zero_mul] using hδ.mul_const (C * ∫ x, ‖J x‖)
  apply norm_eq_zero.mp
  exact le_antisymm (le_of_tendsto_of_tendsto' hlim.norm hright hbound) (norm_nonneg _)



end Problem
