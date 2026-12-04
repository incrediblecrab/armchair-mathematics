```lean
open scoped BigOperators

theorem ternary_re_inner_self {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] (u : U) : (inner ℂ u u).re = ‖u‖ ^ 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) u u
  simp only [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at h
  change 0 = ‖u‖ ^ 2 - 2 * (inner ℂ u u).re + ‖u‖ ^ 2 at h
  linarith

theorem ternary_cut_norm_sq
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 3 => V)) (x : H) :
    ‖x‖ ^ 2 = ‖E x 0‖ ^ 2 + ‖E x 1‖ ^ 2 + ‖E x 2‖ ^ 2 := by
  have hip : inner ℂ x x = ∑ i, inner ℂ (E x i) (E x i) := by
    rw [← E.inner_map_map x x]
    rfl
  rw [Fin.sum_univ_three] at hip
  simpa only [Complex.add_re, ternary_re_inner_self, add_assoc] using congrArg Complex.re hip

theorem ternary_cut_operator_and_cylinder_bounds
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 3 => V))
    (A : H →L[ℂ] H) (X : V →L[ℂ] V)
    {q : ℝ} (hq : q ≤ 1) (hX : ‖X‖ ≤ 3 * q)
    (h₀ : ∀ x, E (A x) 0 = X (E x 1))
    (h₁ : ∀ x, E (A x) 1 = -X (E x 2))
    (h₂ : ∀ x, E (A x) 2 = (3 : ℂ) • E x 0) :
    ‖A‖ ≤ 3 ∧ ∀ (x y : H) (v w : V),
      (∀ i, E x i = v) → (∀ i, E y i = w) →
      inner ℂ y (A x) = inner ℂ y x ∧
      ‖A x‖ ^ 2 = 3 * ‖x‖ ^ 2 + 2 * ‖X v‖ ^ 2 ∧
      ‖A x‖ ^ 2 ≤ (3 + 6 * q ^ 2) * ‖x‖ ^ 2 := by
  have he (x : H) : ‖A x‖ ^ 2 =
      ‖X (E x 1)‖ ^ 2 + ‖X (E x 2)‖ ^ 2 + 9 * ‖E x 0‖ ^ 2 := by
    rw [ternary_cut_norm_sq E (A x), h₀, h₁, h₂, norm_neg, norm_smul]
    norm_num <;> ring
  have hsq (r : ℝ) (hr : ‖X‖ ≤ r) (v : V) : ‖X v‖ ^ 2 ≤ r ^ 2 * ‖v‖ ^ 2 := by
    have h := (X.le_opNorm v).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg v))
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2
  constructor
  · apply A.opNorm_le_bound (by norm_num)
    intro x
    have hr : ‖X‖ ≤ 3 := by linarith
    have h : ‖A x‖ ^ 2 ≤ (3 * ‖x‖) ^ 2 := by
      nlinarith only [he x, ternary_cut_norm_sq E x, hsq 3 hr (E x 1), hsq 3 hr (E x 2)]
    simpa only [Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_sq (show 0 ≤ 3 * ‖x‖ by positivity)] using Real.sqrt_le_sqrt h
  · intro x y v w hx hy
    have hip (u u' : H) : inner ℂ u u' = ∑ i, inner ℂ (E u i) (E u' i) := by
      rw [← E.inner_map_map u u']
      rfl
    have hv : ‖x‖ ^ 2 = 3 * ‖v‖ ^ 2 := by
      rw [ternary_cut_norm_sq E x]
      simp only [hx]
      ring
    have hz : ‖A x‖ ^ 2 = 3 * ‖x‖ ^ 2 + 2 * ‖X v‖ ^ 2 := by
      rw [he x, hv]
      simp only [hx]
      ring
    refine ⟨?_, hz, ?_⟩
    · rw [hip y (A x), hip y x]
      simp only [Fin.sum_univ_three, h₀, h₁, h₂, hx, hy, inner_neg_right, inner_smul_right]
      ring
    · rw [hz, hv]
      nlinarith only [hsq (3 * q) hX v]

theorem commutant_essential_norm_minimum
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (B : H →L[ℂ] H)
    (h : ∀ K : H →L[ℂ] H, IsCompactOperator K → ‖B‖ ≤ ‖B - K‖) :
    IsLeast (Set.range (fun K : {K : H →L[ℂ] H // IsCompactOperator K} => ‖B - K.val‖)) ‖B‖ := by
  have h₀ : IsCompactOperator (0 : H →L[ℂ] H) := by exact?
  constructor
  · exact ⟨⟨0, h₀⟩, by simp⟩
  · rintro _ ⟨⟨K, hK⟩, rfl⟩
    exact h K hK
```
