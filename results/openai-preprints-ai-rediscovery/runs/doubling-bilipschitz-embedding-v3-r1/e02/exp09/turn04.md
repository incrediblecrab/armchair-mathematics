```lean
open scoped RealInnerProductSpace

theorem ann_split_chart {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (p q : H) (u v : K) (hpq : ⟪p,q⟫_ℝ = 0) (huv : ⟪u,v⟫_ℝ = 0)
    (hp : ‖p‖/2 ≤ ‖u‖) (hp' : ‖u‖ ≤ ‖p‖)
    (hq : ‖q‖/2 ≤ ‖v‖) (hq' : ‖v‖ ≤ ‖q‖) :
    ‖p+q‖/2 ≤ ‖u+v‖ ∧ ‖u+v‖ ≤ ‖p+q‖ := by
  have a := norm_add_sq_real p q
  have b := norm_add_sq_real u v
  rw [hpq] at a
  rw [huv] at b
  have l := pow_le_pow_left₀ (by positivity : 0 ≤ ‖p‖/2) hp 2
  have m := pow_le_pow_left₀ (by positivity : 0 ≤ ‖q‖/2) hq 2
  have l' := pow_le_pow_left₀ (norm_nonneg _) hp' 2
  have m' := pow_le_pow_left₀ (norm_nonneg _) hq' 2
  constructor
  · apply (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp
    nlinarith only [a,b,l,m]
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith only [a,b,l',m']

theorem ann_pinned_parent (z w : ℂ)
    (hz : z ∈ ({0, 1, 2 + Complex.I} : Set ℂ))
    (hw : w ∈ ({0, 1, 2 + Complex.I} : Set ℂ)) :
    dist z w / 2 ≤ dist z.re w.re ∧ dist z.re w.re ≤ dist z w := by
  have H : (z.im-w.im)^2 ≤ (z.re-w.re)^2 := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz hw
    rcases hz with h|h|h <;> subst z <;>
      rcases hw with h|h|h <;> subst w <;> norm_num
  have hn : ‖z-w‖^2 = (z.re-w.re)^2 + (z.im-w.im)^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two]
  simp only [dist_eq_norm, Real.norm_eq_abs]
  constructor
  · apply (sq_le_sq₀ (by positivity) (abs_nonneg _)).mp
    rw [div_pow, sq_abs]
    nlinarith only [H,hn]
  · apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs,hn]
    linarith [sq_nonneg (z.im-w.im)]

theorem ann_pinned_blind {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : ℂ →ₗ[ℝ] E) (h : L (2 + Complex.I) = (2 : ℝ) • L 1) (t : ℝ) :
    L (1 + t • Complex.I) = L (1 - t • Complex.I) := by
  have ht : (2 + Complex.I : ℂ) = (2 : ℝ) • (1 : ℂ) + Complex.I := by norm_num
  rw [ht, map_add, map_smul] at h
  have hi : L Complex.I = 0 := add_left_cancel (h.trans (add_zero _).symm)
  simp [hi]

theorem ann_symmetric_pair {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e v : H) (t : ℝ)
    (hev : ⟪e,v⟫_ℝ = 0) :
    ‖e + t • v‖ = ‖e - t • v‖ ∧
    dist (e + t • v) e = dist (e - t • v) e ∧
    dist (e + t • v) (e - t • v) = 2*|t|*‖v‖ := by
  have h : ⟪e,t • v⟫_ℝ = 0 := by simp [real_inner_smul_right, hev]
  constructor
  · have a := norm_add_sq_real e (t • v)
    have b := norm_sub_sq_real e (t • v)
    rw [h] at a b
    exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith))
  constructor
  · simp [dist_eq_norm, sub_eq_add_neg]
  · rw [dist_eq_norm, show e + t • v - (e - t • v) = (2 : ℝ) • (t • v) by
          rw [two_smul]; abel, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
```
