```lean
open scoped BigOperators ComplexConjugate
open InnerProductSpace

theorem hardy_mellin_anchor_budget {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (k : MellinNode → E)
    (hk : ∀ x y, inner ℂ (k x) (k y) = 1 / mellinDen x y)
    (T : Finset MellinNode) (c : MellinNode → ℂ) (h g : E)
    (hg : g = ∑ t ∈ T, c t • k t)
    (hmatch : ∀ t ∈ T, inner ℂ (k t) h = inner ℂ (k t) g)
    (x : MellinNode) :
    ‖g‖ ^ 2 ≤ ‖h‖ ^ 2 ∧
    ‖inner ℂ (k x) h - inner ℂ (k x) g‖ ^ 2 ≤
      (‖∏ t ∈ T, mellinFactor t x‖ ^ 2 / (2 * (x : ℂ).re)) *
        (‖h‖ ^ 2 - ‖g‖ ^ 2) := by
  classical
  let e := h - g
  have he (t : MellinNode) (ht : t ∈ T) : inner ℂ (k t) e = 0 := by
    rw [show e = h - g from rfl, inner_sub_right, hmatch t ht, sub_self]
  have horth : inner ℂ g e = 0 := calc
    _ = inner ℂ (∑ t ∈ T, c t • k t) e := congrArg (fun v => inner ℂ v e) hg
    _ = 0 := by
      simp only [sum_inner, inner_smul_left]
      exact Finset.sum_eq_zero (fun t ht => by rw [he t ht, mul_zero])
  have hgh : inner ℂ g h = inner ℂ g g := sub_eq_zero.mp (by
    simpa only [e, inner_sub_right] using horth)
  have hself : (inner ℂ g g).re = ‖g‖ ^ 2 := by
    first
    | exact inner_self_eq_norm_sq (𝕜 := ℂ) g
    | simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have henergy : ‖e‖ ^ 2 = ‖h‖ ^ 2 - ‖g‖ ^ 2 := by
    dsimp only [e]
    rw [norm_sub_rev, norm_sub_sq (𝕜 := ℂ)]
    change ‖g‖ ^ 2 - 2 * (inner ℂ g h).re + ‖h‖ ^ 2 = _
    rw [hgh, hself]
    ring
  refine ⟨by linarith only [henergy, sq_nonneg ‖e‖], ?_⟩
  obtain ⟨r, hr, hkeep⟩ := mellin_project_gram k hk T
  have hd : mellinDen x x = ((2 * (x : ℂ).re : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [mellinDen, two_mul]
  have hx : 0 ≤ 2 * (x : ℂ).re := by linarith [x.property]
  have hrnorm : ‖r x‖ ^ 2 = ‖∏ t ∈ T, mellinFactor t x‖ ^ 2 / (2 * (x : ℂ).re) := calc
    _ = ‖inner ℂ (r x) (r x)‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [norm_pow, Real.norm_eq_abs]
    _ = _ := by
      rw [hr x x, hd, norm_div, norm_mul, Complex.norm_conj]
      simp [pow_two, Real.norm_eq_abs, abs_of_nonneg hx]
  rw [← inner_sub_right]
  change ‖inner ℂ (k x) e‖ ^ 2 ≤ _
  rw [← hkeep e he x, ← hrnorm, ← henergy, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2
```
