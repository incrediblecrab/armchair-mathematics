```lean
/-- At a routed fork, either a heavy part of the transversal embeds in the
chord's normal hyperplane, or one can increase the mean sum of the two arm
lengths without changing which two transversal vertices are used. -/
theorem balanced_fork_or_heavy_hyperplane
    {X E : Type*} [Fintype X] [PseudoMetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (hw₁ : ∑ x, w x = 1)
    (s a L : ℝ) (hs : 0 < s) (ha : 0 < a)
    (hsep : ∀ x y : X, x ≠ y → s ≤ dist x y)
    (u : X → E) (hu : ∀ x y, a * dist x y ≤ dist (u x) (u y) ∧
      dist (u x) (u y) ≤ L * dist x y)
    (p q e : E) (he : ‖e‖ = 1) (hchord : inner ℝ (q - p) e = dist p q) :
    (∃ A : Finset X, 1/2 < ∑ x ∈ A, w x ∧
      ∃ G : X → E, (∀ x, inner ℝ (G x) e = 0) ∧
        ∀ x ∈ A, ∀ y ∈ A,
          (a/2) * dist x y ≤ dist (G x) (G y) ∧
            dist (G x) (G y) ≤ L * dist x y) ∨
    (∃ left right : X → X → X,
      (∀ x y, (left x y = x ∧ right x y = y) ∨
        (left x y = y ∧ right x y = x)) ∧
      ∀ x, dist p q + a*s/8 ≤
        ∑ y, w y * (dist p (u (left x y)) + dist (u (right x y)) q)) := by
  classical
  let h (x : X) := inner ℝ (u x) e
  let G (x : X) := u x - h x • e
  let B (x : X) := Finset.univ.filter (fun y => |h y - h x| < a*s/4)
  have py (x y : X) :
      dist (G x) (G y)^2 = dist (u x) (u y)^2 - (h x - h y)^2 := by
    have hd : G x - G y = (u x - u y) - (h x - h y) • e := by
      dsimp only [G]
      rw [sub_smul]
      abel
    simp only [dist_eq_norm, hd]
    rw [norm_sub_sq_real (u x - u y) ((h x - h y) • e)]
    simp only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_right, inner_sub_left, h]
    ring
  by_cases H : ∃ x, 1/2 < ∑ y ∈ B x, w y
  · obtain ⟨x, hx⟩ := H
    refine Or.inl ⟨B x, hx, G, ?_, ?_⟩
    · intro z
      simp [G, h, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    · intro y hy z hz
      have Hpy := py y z
      constructor
      · by_cases heq : y = z
        · simp [heq]
        have hy' : |h y - h x| < a*s/4 := (Finset.mem_filter.mp hy).2
        have hz' : |h z - h x| < a*s/4 := (Finset.mem_filter.mp hz).2
        obtain ⟨yl, yr⟩ := abs_lt.mp hy'
        obtain ⟨zl, zr⟩ := abs_lt.mp hz'
        have hd := mul_le_mul_of_nonneg_left (hsep y z heq) ha.le
        have hab : |h y - h z| ≤ (a/2) * dist y z :=
          abs_le.mpr ⟨by linarith only [yl, zr, hd], by linarith only [yr, zl, hd]⟩
        have A := pow_le_pow_left₀ (abs_nonneg _) hab 2
        rw [sq_abs] at A
        have U := pow_le_pow_left₀ (mul_nonneg ha.le dist_nonneg) (hu y z).1 2
        apply le_of_not_gt
        intro hbad
        nlinarith only [Hpy, A, U, mul_self_lt_mul_self dist_nonneg hbad,
          sq_nonneg (a * dist y z)]
      · apply le_trans _ (hu y z).2
        apply le_of_not_gt
        intro hbad
        nlinarith only [Hpy, sq_nonneg (h y - h z), mul_self_lt_mul_self dist_nonneg hbad]
  · have gain (x : X) : a*s/8 ≤ ∑ y, w y * |h y - h x| := by
      have small : (∑ y, if |h y - h x| < a*s/4 then w y else 0) ≤ 1/2 := by
        simpa only [B, Finset.sum_filter] using
          (le_of_not_gt (fun hx => H ⟨x, hx⟩) : (∑ y ∈ B x, w y) ≤ 1/2)
      have total : a*s/4 ≤ (∑ y, w y * |h y - h x|) +
          (∑ y, if |h y - h x| < a*s/4 then w y else 0) * (a*s/4) := by
        calc
          a*s/4 = ∑ y, w y * (a*s/4) := by rw [← Finset.sum_mul, hw₁, one_mul]
          _ ≤ ∑ y, (w y * |h y - h x| +
              (if |h y - h x| < a*s/4 then w y else 0) * (a*s/4)) := by
            apply Finset.sum_le_sum
            intro y _
            by_cases hy : |h y - h x| < a*s/4
            · rw [if_pos hy]
              linarith only [mul_nonneg (hw y) (abs_nonneg (h y - h x))]
            · rw [if_neg hy, zero_mul, add_zero]
              exact mul_le_mul_of_nonneg_left (le_of_not_gt hy) (hw y)
          _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_mul]
      have bound := mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ a*s/4)
      linarith only [bound, total]
    let left (x y : X) := if h x ≤ h y then y else x
    let right (x y : X) := if h x ≤ h y then x else y
    refine Or.inr ⟨left, right, ?_, ?_⟩
    · intro x y
      by_cases hc : h x ≤ h y <;> simp [left, right, hc]
    · have scalar (v z : E) : inner ℝ v e - inner ℝ z e ≤ dist v z := by
        rw [← inner_sub_left, dist_eq_norm]
        simpa only [he, mul_one] using real_inner_le_norm (v - z) e
      have chord : inner ℝ q e - inner ℝ p e = dist p q := by
        simpa only [inner_sub_left] using hchord
      have arms (x y : X) : dist p q + |h y - h x| ≤
          dist p (u (left x y)) + dist (u (right x y)) q := by
        have A := scalar (u (left x y)) p
        have C := scalar q (u (right x y))
        rw [dist_comm (u (left x y)) p] at A
        rw [dist_comm q (u (right x y))] at C
        change h (left x y) - inner ℝ p e ≤ _ at A
        change inner ℝ q e - h (right x y) ≤ _ at C
        have diff : h (left x y) - h (right x y) = |h y - h x| := by
          by_cases hc : h x ≤ h y
          · simp [left, right, hc, abs_of_nonneg (sub_nonneg.mpr hc)]
          · simp only [left, right, if_neg hc, abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hc))]
            ring
        linarith only [A, C, chord, diff]
      intro x
      calc
        dist p q + a*s/8 ≤ dist p q + ∑ y, w y * |h y - h x| :=
          add_le_add_right (gain x) _
        _ = ∑ y, w y * (dist p q + |h y - h x|) := by
          simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw₁, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (arms x y) (hw y)
```
