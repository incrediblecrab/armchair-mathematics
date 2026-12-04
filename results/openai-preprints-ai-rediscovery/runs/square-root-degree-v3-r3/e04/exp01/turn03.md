```lean
theorem qf_inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    f x = ∑ s : Finset ι, fourierCoeff f s * character s x := by
  classical
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have expand (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        ∑ s : Finset ι, character s y * character s x := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  have delta (y : Cube ι) :
      ∏ i, (sign (y i) * sign (x i) + 1) =
        if y = x then (Fintype.card (Cube ι) : ℝ) else 0 := by
    split_ifs with h
    · subst y
      have he (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
        cases hh : x i <;> norm_num [sign, hh]
      simp [he, Cube]
    · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := Function.ne_iff.mp h
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  calc
    f x = average (fun y => f y * ∏ i, (sign (y i) * sign (x i) + 1)) := by
      unfold average
      simp_rw [delta]
      simp [mul_ite, mul_left_comm]
    _ = _ := by
      simp only [expand, fourierCoeff, average, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]

open Classical in
noncomputable def qfPoint {ι : Type*} (u : Finset ι) : Cube ι :=
  fun i => decide (i ∈ u)

theorem qf_character_point {ι : Type*} [DecidableEq ι] (t u : Finset ι) :
    character t (qfPoint u) = (-1 : ℝ) ^ (t ∩ u).card := by
  classical
  unfold character
  calc
    _ = ∏ i ∈ t ∩ u, sign (qfPoint u i) := by
      symm
      apply Finset.prod_subset Finset.inter_subset_left
      intro i hit hi
      have hn : i ∉ u := fun h => hi (Finset.mem_inter.mpr ⟨hit, h⟩)
      simp [qfPoint, sign, hn]
    _ = ∏ _i ∈ t ∩ u, (-1 : ℝ) := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [qfPoint, sign, (Finset.mem_inter.mp hi).2]
    _ = _ := by simp

theorem qf_local_kernel {ι : Type*} (s t : Finset ι) :
    (∑ u ∈ s.powerset, (-1 : ℝ) ^ u.card * character t (qfPoint u)) =
      if s ⊆ t then (2 : ℝ)^s.card else 0 := by
  classical
  have ht (u : Finset ι) :
      (-1 : ℝ)^u.card * character t (qfPoint u) =
        ∏ i ∈ u, (if i ∈ t then (1 : ℝ) else -1) := by
    have hc : character t (qfPoint u) = character u (qfPoint t) := by
      rw [qf_character_point, qf_character_point, Finset.inter_comm]
    rw [hc, character, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ t <;> simp [qfPoint, sign, h]
  calc
    _ = ∑ u ∈ s.powerset, ∏ i ∈ u, (if i ∈ t then (1 : ℝ) else -1) := by
      simp_rw [ht]
    _ = ∏ i ∈ s, ((if i ∈ t then (1 : ℝ) else -1) + 1) := by
      simp [Finset.prod_add]
    _ = _ := by
      split_ifs with h
      · calc
          _ = ∏ _i ∈ s, (2 : ℝ) := by
            apply Finset.prod_congr rfl
            intro i hi
            norm_num [h hi]
          _ = _ := by simp
      · obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp h
        apply Finset.prod_eq_zero hi
        norm_num [hit]

theorem qf_mixed_difference {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (s : Finset ι) :
    (∑ u ∈ s.powerset, (-1 : ℝ)^u.card * f (qfPoint u)) =
      (2 : ℝ)^s.card *
        ∑ t ∈ Finset.univ.filter (fun t : Finset ι => s ⊆ t), fourierCoeff f t := by
  classical
  calc
    _ = ∑ u ∈ s.powerset, ∑ t : Finset ι,
          fourierCoeff f t * ((-1 : ℝ)^u.card * character t (qfPoint u)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [qf_inversion f (qfPoint u), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = ∑ t : Finset ι, fourierCoeff f t *
          ∑ u ∈ s.powerset, (-1 : ℝ)^u.card * character t (qfPoint u) := by
      rw [Finset.sum_comm]
      simp_rw [Finset.mul_sum]
    _ = _ := by
      simp_rw [qf_local_kernel]
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro t _
      by_cases h : s ⊆ t <;> simp [h, mul_comm]
```
