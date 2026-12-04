```lean
open Filter Topology

theorem compact_escape_norm
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (K : H →L[ℂ] H) (hK : IsCompactOperator K) (u : ℕ → H)
    (R : ℝ) (hR : ∀ n, ‖u n‖ ≤ R)
    (hw : ∀ y : H, Tendsto (fun n => inner ℂ y (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => ‖K (u n)‖) atTop (𝓝 0) := by
  obtain ⟨S, hS, hKS⟩ := hK.image_closedBall_subset_compact R
  have hmem (n : ℕ) : K (u n) ∈ S :=
    hKS ⟨u n, by simpa [Metric.mem_closedBall] using hR n, rfl⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_contra! hbad
  choose i hi hd using hbad
  have hi' : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
  obtain ⟨y, _, φ, hφ, hlim⟩ := hS.tendsto_subseq (fun n => hmem (i n))
  have hl : Tendsto (fun n => K (u (i (φ n)))) atTop (𝓝 y) := hlim
  have wc := (hw (ContinuousLinearMap.adjoint K y)).comp (hi'.comp hφ.tendsto_atTop)
  have wz : Tendsto (fun n => inner ℂ y (K (u (i (φ n))))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.adjoint_inner_left] using wc
  have hc : Continuous (fun z : H => inner ℂ y z) := by fun_prop
  have hyy : inner ℂ y y = 0 := tendsto_nhds_unique (hc.continuousAt.tendsto.comp hl) wz
  have hy : y = 0 := inner_self_eq_zero.mp hyy
  have hle : ε ≤ ‖y‖ := le_of_tendsto_of_tendsto' tendsto_const_nhds hl.norm
    (fun n => by simpa [Real.dist_eq] using hd (φ n))
  exact hε.not_ge (by simpa only [hy, norm_zero] using hle)

theorem commutant_norm_le_of_escape
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (D : ℕ → H →L[ℂ] H) (B K : H →L[ℂ] H)
    (hBD : ∀ n, Commute B (D n)) {r : ℝ} (hr : 0 < r)
    (hD : ∀ x : H, Tendsto (fun n => ‖D n x‖) atTop (𝓝 (r * ‖x‖)))
    (hK : ∀ x : H, Tendsto (fun n => ‖K (D n x)‖) atTop (𝓝 0)) :
    ‖B‖ ≤ ‖B - K‖ := by
  apply B.opNorm_le_bound (norm_nonneg _)
  intro x
  have hR : Tendsto (fun n => ‖B - K‖ * ‖D n x‖ + ‖K (D n x)‖)
      atTop (𝓝 (‖B - K‖ * (r * ‖x‖) + 0)) :=
    (tendsto_const_nhds.mul (hD x)).add (hK x)
  have hle (n : ℕ) :
      ‖D n (B x)‖ ≤ ‖B - K‖ * ‖D n x‖ + ‖K (D n x)‖ := by
    have hc : B (D n x) = D n (B x) :=
      congrArg (fun L : H →L[ℂ] H => L x) (hBD n).eq
    calc
      ‖D n (B x)‖ = ‖(B - K) (D n x) + K (D n x)‖ := by
        rw [← hc, sub_apply, sub_add_cancel]
      _ ≤ ‖(B - K) (D n x)‖ + ‖K (D n x)‖ := norm_add_le _ _
      _ ≤ _ := add_le_add ((B - K).le_opNorm _) le_rfl
  have h := le_of_tendsto_of_tendsto' (hD (B x)) hR hle
  by_contra! hbad
  nlinarith only [h, mul_pos hr (sub_pos.mpr hbad)]

theorem norm_le_compact_perturbation_of_ternary_returns
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : ℕ → H →L[ℂ] H) (B K : H →L[ℂ] H) (hK : IsCompactOperator K)
    (hBA : ∀ n, Commute B (A n)) (hbound : ∀ n, ‖A n‖ ≤ 3)
    (hw : ∀ x y : H, Tendsto (fun n => inner ℂ y (A n x)) atTop (𝓝 (inner ℂ y x)))
    (hsecond : ∀ x : H, Tendsto (fun n => ‖A n x‖ ^ 2) atTop (𝓝 (3 * ‖x‖ ^ 2))) :
    ‖B‖ ≤ ‖B - K‖ := by
  let D (n : ℕ) := A n - 1
  apply commutant_norm_le_of_escape D B K (r := Real.sqrt 2)
  · intro n
    change B * (A n - 1) = (A n - 1) * B
    simp only [mul_sub, sub_mul, mul_one, one_mul, (hBA n).eq]
  · positivity
  · intro x
    have hr : Tendsto (fun n => (inner ℂ x (A n x)).re) atTop (𝓝 (inner ℂ x x).re) :=
      (Complex.continuous_re.tendsto _).comp (hw x x)
    have he (n : ℕ) : ‖D n x‖ ^ 2 =
        ‖x‖ ^ 2 - 2 * (inner ℂ x (A n x)).re + ‖A n x‖ ^ 2 := by
      change ‖A n x - x‖ ^ 2 = _
      rw [norm_sub_rev]
      exact norm_sub_sq (𝕜 := ℂ) x (A n x)
    have hh := norm_sub_sq (𝕜 := ℂ) x x
    simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hh
    change 0 = ‖x‖ ^ 2 - 2 * (inner ℂ x x).re + ‖x‖ ^ 2 at hh
    have heq : ‖x‖ ^ 2 - 2 * (inner ℂ x x).re + 3 * ‖x‖ ^ 2 = 2 * ‖x‖ ^ 2 := by
      linarith
    have hs : Tendsto (fun n => ‖D n x‖ ^ 2) atTop (𝓝 (2 * ‖x‖ ^ 2)) := by
      simp_rw [he]
      rw [← heq]
      exact (tendsto_const_nhds.sub (tendsto_const_nhds.mul hr)).add (hsecond x)
    simpa only [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_sq (norm_nonneg _)] using hs.sqrt
  · intro x
    apply compact_escape_norm K hK (fun n => D n x) (4 * ‖x‖)
    · intro n
      change ‖A n x - x‖ ≤ _
      have h := ((A n).le_opNorm x).trans
        (mul_le_mul_of_nonneg_right (hbound n) (norm_nonneg x))
      linarith [norm_sub_le (A n x) x]
    · intro y
      change Tendsto (fun n => inner ℂ y (A n x - x)) atTop (𝓝 0)
      have hc : Tendsto (fun _ : ℕ => inner ℂ y x) atTop (𝓝 (inner ℂ y x)) :=
        tendsto_const_nhds
      simpa only [inner_sub_right, sub_self] using (hw x y).sub hc
```
