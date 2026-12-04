```lean
private theorem tw_kernel {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : Cube ι) :
    (∑ s : Finset ι, character s x * character s y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  have he : (∑ s : Finset ι, character s x * character s y) =
      ∏ i : ι, (1 + sign (x i) * sign (y i)) := by
    rw [Finset.prod_one_add]
    simp [character, Finset.prod_mul_distrib]
  rw [he]
  by_cases h : x = y
  · subst y
    simp [pack_sign_sq, Cube]
  · have hn : ∃ i, x i ≠ y i := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hn
    rw [if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases hx : x i <;> cases hy : y i <;> simp_all [sign]

private theorem tw_inverse {ι : Type*} [Fintype ι] [DecidableEq ι] (f : Cube ι → ℝ)
    (x : Cube ι) :
    (∑ s : Finset ι, fourierCoeff f s * character s x) = f x := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι,
        f y * (character s y * character s x) := by
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, c,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * ∑ s : Finset ι, character s y * character s x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = f x := by
      simp [tw_kernel, c, mul_ite, mul_comm, mul_left_comm, hc, c] <;> field_simp [c] 

private def tw_point {ι : Type*} [DecidableEq ι] (u : Finset ι) : Cube ι :=
  fun i => decide (i ∈ u)

private theorem tw_point_char {ι : Type*} [DecidableEq ι] (u t : Finset ι) :
    character t (tw_point u) = ∏ i ∈ u, (if i ∈ t then (-1:ℝ) else 1) := by
  classical
  have h (s v : Finset ι) :
      (∏ i ∈ s, (if i ∈ v then (-1:ℝ) else 1)) = (-1:ℝ)^(s ∩ v).card := by
    rw [← Finset.prod_filter]
    simp [Finset.filter_mem_eq_inter]
  calc
    _ = ∏ i ∈ t, (if i ∈ u then (-1:ℝ) else 1) := by simp [character,tw_point,sign]
    _ = _ := by rw [h, h, Finset.inter_comm]

private theorem tw_face_char {ι : Type*} [DecidableEq ι] (s t : Finset ι) :
    (∑ u ∈ s.powerset, (-1 : ℝ)^u.card * character t (tw_point u)) =
      if s ⊆ t then (2:ℝ)^s.card else 0 := by
  classical
  let g (i : ι) : ℝ := if i ∈ t then 1 else -1
  have h (u : Finset ι) : (-1 : ℝ)^u.card * character t (tw_point u) =
      ∏ i ∈ u, g i := by
    rw [tw_point_char, ← Finset.prod_const (b := (-1:ℝ)), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    by_cases h : i ∈ t <;> simp [h,g]
  simp_rw [h]
  rw [← Finset.prod_one_add]
  by_cases hs : s ⊆ t
  · rw [if_pos hs]
    calc
      _ = ∏ _i ∈ s, (2:ℝ) := Finset.prod_congr rfl fun i hi => by simp [g,hs hi]; norm_num
      _ = _ := by simp
  · rw [if_neg hs]
    obtain ⟨i,hi,ht⟩ := Finset.not_subset.mp hs
    exact Finset.prod_eq_zero hi (by simp [g,ht])
```
