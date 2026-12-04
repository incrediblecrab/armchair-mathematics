```lean
open Set Filter MeasureTheory
open scoped Topology

local notation "V₃" => EuclideanSpace ℝ (Fin 3)

/-- For a fixed shrinking profile, moving the center arbitrarily fast cannot
remove an obstruction in the pressure-free momentum tests.

At the sampled times, `s` represents `r*r'` and `b` represents `r*a'`.
`H`, `S`, and `J` give the stationary, dilation, and translation terms
against the tests. The energy test fixes the limiting dilation coefficient.
Although `b` need not converge or even be bounded, one fixed translation
vector must then satisfy *all* the limiting tests simultaneously. -/
theorem frozen_drift_of_shrinking_profile_balances {ι : Type*}
    {f : V₃ → ℝ → V₃} (hf : AdmissibleForce f)
    (r τ s : ℕ → ℝ) (a b : ℕ → V₃)
    (hr : ∀ n, 0 < r n) (hr0 : Tendsto r atTop (𝓝 0))
    (hτ : ∀ n, 0 ≤ τ n)
    {M K ν : ℝ} (hM : 0 < M)
    (q : V₃ → (V₃ →L[ℝ] ℝ)) (hq : Integrable q)
    (φ : ι → V₃ → (V₃ →L[ℝ] ℝ)) (hφ : ∀ i, Integrable (φ i))
    (H S : ι → ℝ) (J : V₃ →ₗ[ℝ] (ι → ℝ))
    (henergy : ∀ n, M * s n + 2 * ν * K =
      2 * (r n ^ 3 * ∫ y : V₃, (q y) (f (a n + r n • y) (τ n))))
    (hmomentum : ∀ n i, H i - s n * S i - J (b n) i =
      r n ^ 3 * ∫ y : V₃, (φ i y) (f (a n + r n • y) (τ n))) :
    ∃ b₀ : V₃, ∀ i, H i + (2 * ν * K / M) * S i = J b₀ i := by
  obtain ⟨C, hC⟩ := hf.decay 0 0
  have hfC (n : ℕ) (x : V₃) : ‖f x (τ n)‖ ≤ C := by
    have h : ‖(↿f) (x, τ n)‖ ≤ C / (1 + ‖x‖ + τ n) ^ (0 : ℝ) := by
      simpa using hC x (τ n) (hτ n)
    simpa using h
  have hk (k : ℝ) : Tendsto (fun _ : ℕ => k) atTop (𝓝 k) := tendsto_const_nhds
  let R (g : V₃ → (V₃ →L[ℝ] ℝ)) (n : ℕ) : ℝ :=
    r n ^ 3 * ∫ y : V₃, (g y) (f (a n + r n • y) (τ n))
  have hR (g : V₃ → (V₃ →L[ℝ] ℝ)) (hg : Integrable g) :
      Tendsto (R g) atTop (𝓝 0) := by
    let B : ℝ := ∫ y : V₃, C * ‖g y‖
    have hi : Integrable (fun y => C * ‖g y‖) := hg.norm.const_mul C
    have hbound (n : ℕ) : |R g n| ≤ r n ^ 3 * B := by
      have hmajor : ∀ᵐ y ∂volume,
          ‖(g y) (f (a n + r n • y) (τ n))‖ ≤ C * ‖g y‖ :=
        Filter.Eventually.of_forall fun y => calc
          _ ≤ ‖g y‖ * ‖f (a n + r n • y) (τ n)‖ := (g y).le_opNorm _
          _ ≤ ‖g y‖ * C := mul_le_mul_of_nonneg_left (hfC n _) (norm_nonneg _)
          _ = C * ‖g y‖ := mul_comm _ _
      have hI : ‖∫ y : V₃, (g y) (f (a n + r n • y) (τ n))‖ ≤ B := by
        first
        | exact norm_integral_le_of_norm_le hi hmajor
        | exact (norm_integral_le_integral_norm _).trans
            (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
              hi hmajor)
      dsimp only [R]
      rw [abs_mul, abs_of_nonneg (pow_nonneg (hr n).le 3)]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hI)
        (pow_nonneg (hr n).le 3)
    have hB : Tendsto (fun n => r n ^ 3 * B) atTop (𝓝 0) := by
      simpa using (hr0.pow 3).mul (hk B)
    rw [Metric.tendsto_nhds] at hB ⊢
    intro ε hε
    filter_upwards [hB ε hε] with n hn
    rw [Real.dist_eq, sub_zero] at hn ⊢
    exact (hbound n).trans_lt ((le_abs_self _).trans_lt hn)
  have he : Tendsto (fun n => M * s n + 2 * ν * K) atTop (𝓝 0) := by
    have heq : (fun n => M * s n + 2 * ν * K) = (fun n => 2 * R q n) :=
      funext henergy
    rw [heq]
    simpa using (hk 2).mul (hR q hq)
  have hs : Tendsto s atTop (𝓝 (-(2 * ν * K) / M)) := by
    have hlim : Tendsto (fun n => (M * s n + 2 * ν * K - 2 * ν * K) / M)
        atTop (𝓝 ((0 - 2 * ν * K) / M)) :=
      (he.sub (hk (2 * ν * K))).div (hk M) hM.ne'
    have heq : (fun n => (M * s n + 2 * ν * K - 2 * ν * K) / M) = s := by
      funext n
      field_simp [hM.ne'] <;> ring
    simpa only [heq, zero_sub] using hlim
  let target : ι → ℝ := fun i => H i + (2 * ν * K / M) * S i
  have hall : Tendsto (fun n => J (b n)) atTop (𝓝 target) := by
    apply tendsto_pi_nhds.mpr
    intro i
    have heq : (fun n => H i - s n * S i - R (φ i) n) =
        (fun n => J (b n) i) := by
      funext n
      have hm : H i - s n * S i - J (b n) i = R (φ i) n := hmomentum n i
      linarith only [hm]
    have hlim : Tendsto (fun n => H i - s n * S i - R (φ i) n) atTop
        (𝓝 (H i - (-(2 * ν * K) / M) * S i - 0)) :=
      (((hk (H i)).sub (hs.mul (hk (S i)))).sub (hR (φ i) (hφ i)))
    rw [heq] at hlim
    simpa only [target, neg_div, neg_mul, sub_neg_eq_add, sub_zero] using hlim
  letI : FiniteDimensional ℝ J.range := by
    first
    | infer_instance
    | apply Module.Finite.of_surjective J.rangeRestrict
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
  have hclosed : IsClosed (J.range : Set (ι → ℝ)) := by
    first | exact J.range.closed_of_finiteDimensional | exact?
  have hmem : target ∈ J.range := hclosed.mem_of_tendsto hall
    (Filter.Eventually.of_forall fun n => show J (b n) ∈ J.range from ⟨b n, rfl⟩)
  obtain ⟨b₀, hb₀⟩ := hmem
  exact ⟨b₀, fun i => (congrFun hb₀ i).symm⟩
```
