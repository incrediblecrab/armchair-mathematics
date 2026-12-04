```lean
/-- It suffices to test the transversal pairs along the edges of a fixed
metric spanner. The gaining edge and its orientation work for every pair
of arm endpoints; using a chord other than the reference chord costs only
a quadratic error in its displacement from `R • e`. -/
theorem spanner_parallel_track_fork
    {X E : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : X → X → Prop) (C a L : ℝ) (hC : 0 < C) (ha : 0 < a)
    (paths : ∀ x y : X, ∃ m : ℕ, ∃ v : ℕ → X,
      v 0 = x ∧ v m = y ∧ (∀ j < m, T (v j) (v (j+1))) ∧
        (∑ j ∈ Finset.range m, dist (v j) (v (j+1))) ≤ C * dist x y)
    (u : X → E)
    (hu : ∀ x y, a * dist x y ≤ dist (u x) (u y) ∧
      dist (u x) (u y) ≤ L * dist x y)
    (e : E) (he : ‖e‖ = 1) :
    (∃ G : X → E, (∀ x, inner ℝ (G x) e = 0) ∧
      ∀ x y, (a/2) * dist x y ≤ dist (G x) (G y) ∧
        dist (G x) (G y) ≤ L * dist x y) ∨
    (∃ i j : X, (T i j ∨ T j i) ∧ i ≠ j ∧
      ∀ (p q : E) (R : ℝ), 0 < R →
        dist p q + (a/(2*C)) * dist i j <
          dist p (u i) + dist (u j) q + ‖(q - p) - R • e‖^2 / (2*R)) := by
  classical
  let h (x : X) := inner ℝ (u x) e
  let t := a / (2*C)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  by_cases H : ∀ x y, T x y → |h x - h y| ≤ t * dist x y
  · have gap (x y : X) : |h x - h y| ≤ (a/2) * dist x y := by
      obtain ⟨m, v, hv0, hvm, hedge, hlen⟩ := paths x y
      have walk (k : ℕ) (hk : k ≤ m) :
          |h (v 0) - h (v k)| ≤
            t * (∑ j ∈ Finset.range k, dist (v j) (v (j+1))) := by
        induction k with
        | zero => simp
        | succ k ih =>
          have hk' : k < m := by omega
          rw [Finset.sum_range_succ, mul_add]
          calc
            |h (v 0) - h (v (k+1))| =
                |(h (v 0) - h (v k)) + (h (v k) - h (v (k+1)))| := by
                  congr 1 <;> ring
            _ ≤ _ := (abs_add_le ..).trans
              (add_le_add (ih hk'.le) (H _ _ (hedge k hk')))
      have total := (walk m le_rfl).trans (mul_le_mul_of_nonneg_left hlen ht)
      rw [hv0, hvm] at total
      calc
        _ ≤ t * (C * dist x y) := total
        _ = (a/2) * dist x y := by
          dsimp only [t]
          field_simp [ne_of_gt hC] <;> ring
    let G (x : X) := u x - h x • e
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
    refine Or.inl ⟨G, ?_, ?_⟩
    · intro x
      simp [G, h, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, he]
    · intro x y
      have hpy := py x y
      constructor
      · have A := pow_le_pow_left₀ (abs_nonneg _) (gap x y) 2
        rw [sq_abs] at A
        have U := pow_le_pow_left₀ (mul_nonneg ha.le dist_nonneg) (hu x y).1 2
        apply le_of_not_gt
        intro hbad
        nlinarith only [hpy, A, U, mul_self_lt_mul_self dist_nonneg hbad,
          sq_nonneg (a * dist x y)]
      · apply le_trans _ (hu x y).2
        apply le_of_not_gt
        intro hbad
        nlinarith only [hpy, sq_nonneg (h x - h y), mul_self_lt_mul_self dist_nonneg hbad]
  · push_neg at H
    obtain ⟨x, y, hxy, hbad⟩ := H
    have oriented : ∃ i j, (T i j ∨ T j i) ∧ t * dist i j < h i - h j := by
      by_cases hc : h y ≤ h x
      · exact ⟨x, y, Or.inl hxy, by
          simpa only [abs_of_nonneg (sub_nonneg.mpr hc)] using hbad⟩
      · refine ⟨y, x, Or.inr hxy, ?_⟩
        rw [dist_comm y x]
        rw [abs_sub_comm (h x) (h y),
          abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hc))] at hbad
        exact hbad
    obtain ⟨i, j, hij, hg⟩ := oriented
    have hne : i ≠ j := by
      rintro rfl
      simpa using hg
    refine Or.inr ⟨i, j, hij, hne, ?_⟩
    intro p q R hR
    have scalar (v z : E) : inner ℝ v e - inner ℝ z e ≤ dist v z := by
      rw [← inner_sub_left, dist_eq_norm]
      simpa only [he, mul_one] using real_inner_le_norm (v - z) e
    have hi := scalar (u i) p
    have hj := scalar q (u j)
    rw [dist_comm (u i) p] at hi
    rw [dist_comm q (u j)] at hj
    change h i - inner ℝ p e ≤ _ at hi
    change inner ℝ q e - h j ≤ _ at hj
    have hd : dist p q = ‖q - p‖ := by rw [dist_comm p q, dist_eq_norm]
    have err : dist p q - inner ℝ (q - p) e ≤ ‖(q - p) - R • e‖^2 / (2*R) := by
      apply (le_div_iff₀ (by positivity : 0 < 2*R)).mpr
      rw [hd, norm_sub_sq_real (q - p) (R • e)]
      simp only [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
      nlinarith only [sq_nonneg (‖q - p‖ - R)]
    rw [inner_sub_left] at err
    change dist p q + t * dist i j < _
    linarith only [hg, hi, hj, err]
```
