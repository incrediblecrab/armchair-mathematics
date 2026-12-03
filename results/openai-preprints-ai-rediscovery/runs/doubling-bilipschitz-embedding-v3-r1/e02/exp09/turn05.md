```lean
theorem ann_norm_sum {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p q : H) :
    ‖p + q‖^2 = ‖p‖^2 + 2 * inner ℝ p q + ‖q‖^2 := by
  first
  | exact norm_add_sq_real p q
  | rw [norm_add_sq_real]; ring
  | simp only [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right,
      real_inner_comm q p]; ring

theorem ann_split_chart {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (p q : H) (u v : K) (hpq : inner ℝ p q = 0) (huv : inner ℝ u v = 0)
    (hp : ‖p‖/2 ≤ ‖u‖) (hp' : ‖u‖ ≤ ‖p‖)
    (hq : ‖q‖/2 ≤ ‖v‖) (hq' : ‖v‖ ≤ ‖q‖) :
    ‖p+q‖/2 ≤ ‖u+v‖ ∧ ‖u+v‖ ≤ ‖p+q‖ := by
  have a := ann_norm_sum p q
  have b := ann_norm_sum u v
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
  simp only [map_add, map_sub, map_smul, hi, smul_zero, add_zero, sub_zero]

theorem ann_symmetric_pair {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (e v : H) (t : ℝ)
    (hev : inner ℝ e v = 0) :
    ‖e + t • v‖ = ‖e - t • v‖ ∧
    dist (e + t • v) e = dist (e - t • v) e ∧
    dist (e + t • v) (e - t • v) = 2*|t|*‖v‖ := by
  have h : inner ℝ e (t • v) = 0 := by simp [real_inner_smul_right, hev]
  have hn : inner ℝ e (-(t • v)) = 0 := by simp [h]
  have a := ann_norm_sum e (t • v)
  have b := ann_norm_sum e (-(t • v))
  rw [h] at a
  rw [hn, ← sub_eq_add_neg, norm_neg] at b
  constructor
  · exact le_antisymm
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [a,b]))
      ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [a,b]))
  constructor
  · simp only [dist_eq_norm, show e + t • v - e = t • v by abel,
      show e - t • v - e = -(t • v) by abel, norm_neg]
  · have he : e + t • v - (e - t • v) = (2 : ℝ) • (t • v) := by
      rw [two_smul]; abel
    simp only [dist_eq_norm, he, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]

theorem ann_pinned_recenter {E T : Type*} [AddCommGroup E] [Module ℝ E]
    (L : ℂ →ₗ[ℝ] E) (hL : L (2 + Complex.I) = (2 : ℝ) • L 1)
    (post : ℝ → ℝ → E → T) (t : ℝ) (ht : 0 < t) :
    let x : ℂ := 1 + t • Complex.I
    let y : ℂ := 1 - t • Complex.I
    let f : ℂ → T := fun z => post (dist z 0) (dist z 1) (L z)
    f x = f y ∧ dist x y = 2*t ∧ dist x 1 = t ∧ dist y 1 = t := by
  dsimp only
  have orth : inner ℝ (1 : ℂ) Complex.I = 0 := by
    have a := ann_norm_sum (1 : ℂ) Complex.I
    have hn : ‖(1 : ℂ) + Complex.I‖^2 = 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num
    rw [hn] at a
    norm_num at a ⊢ <;> linarith
  obtain ⟨h₀,h₁,hd⟩ := ann_symmetric_pair (1 : ℂ) Complex.I t orth
  have hx : dist (1 + t • Complex.I) (1 : ℂ) = t := by
    simp only [dist_eq_norm, show (1 : ℂ) + t • Complex.I - 1 = t • Complex.I by abel,
      norm_smul, Real.norm_eq_abs, abs_of_pos ht, Complex.norm_I, mul_one]
  refine ⟨?_, ?_, hx, h₁.symm.trans hx⟩
  · simp only [dist_zero_right, h₀, h₁, ann_pinned_blind L hL t]
  · simpa only [abs_of_pos ht, Complex.norm_I, mul_one] using hd
```
