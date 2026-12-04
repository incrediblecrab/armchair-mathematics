```lean
theorem sweep_rank_one_step {ι : Type*} [Fintype ι]
    (s f : ι → ℝ) (hs : ∀ i, s i ≤ 1) (ht : ∀ i, s i = 1 → f i = 0)
    (hf : ∃ i, f i ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ (∀ i, s i + t * (f i)^2 ≤ 1) ∧
      (∀ i, s i = 1 → s i + t * (f i)^2 = 1) ∧
      ∃ i, f i ≠ 0 ∧ s i + t * (f i)^2 = 1 := by
  classical
  let S := Finset.univ.filter (fun i => f i ≠ 0)
  let price := fun i => (1 - s i) / (f i)^2
  obtain ⟨i, hi⟩ := hf
  have hn : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image S price hn
  have hj' : f j ≠ 0 := (Finset.mem_filter.mp hj).2
  have hp (k) (hk : f k ≠ 0) : 0 < (f k)^2 := sq_pos_of_ne_zero hk
  have hsj : s j < 1 := lt_of_le_of_ne (hs j) (fun h => hj' (ht j h))
  refine ⟨price j, div_pos (sub_pos.mpr hsj) (hp j hj'), ?_, ?_, j, hj', ?_⟩
  · intro k
    by_cases hk : f k = 0
    · simpa [hk] using hs k
    · have h := (le_div_iff₀ (hp k hk)).mp
          (hmin k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))
      linarith only [h]
  · intro k hk
    simp [ht k hk, hk]
  · dsimp [price]
    rw [div_mul_cancel₀ _ (hp j hj').ne']
    ring

theorem sweep_axis_end_budget (U V g x y C : ℝ)
    (hU : 0 ≤ U) (hy : y^2 ≤ x^2)
    (hC : 4*C ≤ 4-(U+V+2*|g|)) :
    4*C*(U+x^2) ≤ 4*(U+x^2) -
      ((U+x^2)*(V+y^2)-(g+x*y)^2) := by
  have hA : 0 ≤ U+x^2 := by positivity
  have hxy : |x*y| ≤ U+x^2 := abs_le.mpr
    ⟨by nlinarith only [sq_nonneg (x+y),hy,hU],
     by nlinarith only [sq_nonneg (x-y),hy,hU]⟩
  have hg : -(g*(x*y)) ≤ |g|*(U+x^2) := calc
    _ ≤ |g*(x*y)| := neg_le_abs _
    _ = _ := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hxy (abs_nonneg g)
  nlinarith only [mul_le_mul_of_nonneg_right hC hA, hg,
    mul_nonneg hU (show 0 ≤ U+x^2-y^2 by linarith only [hy,hU]), sq_nonneg g]

theorem sweep_corner_identity (A B k r : ℝ) :
    A^2*(1/2+B*r)^2 + 2*k*(1/2+B*r)*(1/2-A*r) +
        B^2*(1/2-A*r)^2 - (A^2*B^2-k^2)*r^2 =
      (A*B+k)/2 + ((A*B-k)*r+(A-B)/2)^2 := by ring

theorem sweep_balanced_corner_budget (U V g A B h r C : ℝ)
    (hs : A+B=2) (ha : A^2=U+h) (hb : B^2=V+h)
    (hC : 4*C ≤ 4-(U+V)+2*g) :
    C ≤ A^2*(1/2+B*r)^2 + 2*(g+h)*(1/2+B*r)*(1/2-A*r) +
        B^2*(1/2-A*r)^2 - (A^2*B^2-(g+h)^2)*r^2 := by
  rw [sweep_corner_identity]
  have hsum : (A+B)^2=4 := by rw [hs]; norm_num
  nlinarith only [hsum,ha,hb,hC,sq_nonneg ((A*B-(g+h))*r+(A-B)/2)]
```
