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
    norm_num [pack_sign_sq, Cube]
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
  calc
    _ = c⁻¹ * ∑ s : Finset ι, ∑ y : Cube ι,
        f y * (character s y * character s x) := by
      simp only [coeffAvg (inferInstance : Fintype (Cube ι)), average, c,
        Finset.mul_sum, Finset.sum_mul, mul_assoc]
    _ = c⁻¹ * ∑ y : Cube ι, f y * ∑ s : Finset ι, character s y * character s x := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = f x := by simp [tw_kernel, c, mul_ite, mul_comm]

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

private theorem tw_face_transform {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : Cube ι → ℝ) :
    (∑ u ∈ s.powerset, (-1 : ℝ)^u.card * f (tw_point u)) =
      (2:ℝ)^s.card * ∑ t ∈ Finset.univ.filter (s ⊆ ·), fourierCoeff f t := by
  classical
  calc
    _ = ∑ u ∈ s.powerset, ∑ t : Finset ι,
        fourierCoeff f t * ((-1 : ℝ)^u.card * character t (tw_point u)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← tw_inverse f (tw_point u), Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, tw_face_char, Finset.sum_filter]
      simp [Finset.mul_sum, mul_ite, mul_comm]

private theorem tw_even_face {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : Cube ι → ℝ) (hf : IsBoolean f) :
    ∃ z : ℤ, (2:ℝ)^s.card * (∑ t ∈ Finset.univ.filter (s ⊆ ·), fourierCoeff f t)
      = 2*(z:ℝ) := by
  classical
  let b (u : Finset ι) : ℤ := if f (tw_point u) = -1 then -1 else 0
  have hb (u : Finset ι) : f (tw_point u) = 1 + 2*(b u : ℝ) := by
    rcases hf (tw_point u) with h | h <;> norm_num [b,h]
  have hn : ¬s ⊆ (∅ : Finset ι) := by
    obtain ⟨i,hi⟩ := hs
    exact fun h => Finset.notMem_empty i (h hi)
  have hc : (∑ u ∈ s.powerset, (-1:ℝ)^u.card) = 0 := by
    simpa [character,hn] using tw_face_char s ∅
  refine ⟨∑ u ∈ s.powerset, (-1:ℤ)^u.card * b u, ?_⟩
  rw [← tw_face_transform]
  push_cast
  simp_rw [hb, mul_add, mul_one]
  rw [Finset.sum_add_distrib, hc, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by ring

private theorem tw_collect {α : Type*} (s : Finset α) (a : α → ℝ)
    (h : ∀ i ∈ s, ∃ z : ℤ, a i = 2*(z:ℝ)) :
    ∃ z : ℤ, (∑ i ∈ s, a i) = 2*(z:ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i t hi ih =>
    obtain ⟨z,hz⟩ := h i (by simp)
    obtain ⟨w,hw⟩ := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact ⟨z+w, by rw [Finset.sum_insert hi,hz,hw,Int.cast_add,mul_add]⟩

theorem local_fourier_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (s : Finset ι) (hs : s.Nonempty)
    (d : ℕ) (hcap : ∀ t : Finset ι, s ⊆ t → fourierCoeff f t ≠ 0 → t.card ≤ d) :
    ∃ z : ℤ, (2:ℝ)^d * fourierCoeff f s = 2*(z:ℝ) := by
  classical
  generalize he : d - s.card = m
  induction m using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    by_cases hzero : fourierCoeff f s = 0
    · exact ⟨0, by simp [hzero]⟩
    have hsd := hcap s (Finset.Subset.refl s) hzero
    let U := Finset.univ.filter (s ⊆ ·)
    have hmem : s ∈ U := by simp [U]
    obtain ⟨z,hz⟩ := tw_even_face s hs f hf
    have hmul := congrArg ((2:ℝ)^(d-s.card) * ·) hz
    change (2:ℝ)^(d-s.card) * ((2:ℝ)^s.card * (∑ t ∈ U, fourierCoeff f t)) =
      (2:ℝ)^(d-s.card) * (2*(z:ℝ)) at hmul
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hsd] at hmul
    have hint (t : Finset ι) (ht : t ∈ U.erase s) :
        ∃ v : ℤ, (2:ℝ)^d * fourierCoeff f t = 2*(v:ℝ) := by
      obtain ⟨hne,ht'⟩ := Finset.mem_erase.mp ht
      have hst : s ⊆ t := (Finset.mem_filter.mp ht').2
      have hlt : s.card < t.card := Finset.card_lt_card (lt_of_le_of_ne hst (Ne.symm hne))
      by_cases hzt : fourierCoeff f t = 0
      · exact ⟨0, by simp [hzt]⟩
      have htd := hcap t hst hzt
      exact ih (d-t.card) (by omega) t (hs.mono hst)
        (fun v hv => hcap v (hst.trans hv)) rfl
    obtain ⟨w,hw⟩ := tw_collect (U.erase s) _ hint
    rw [Finset.mul_sum, ← Finset.sum_erase_add _ _ hmem, hw] at hmul
    refine ⟨(2:ℤ)^(d-s.card)*z-w, ?_⟩
    push_cast
    linarith only [hmul]

theorem local_singleton_class_grid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : Cube ι → ℝ) (hf : IsBoolean f) (A : Finset ι) (d : ℕ)
    (hpos : ∀ i ∈ A, 0 < fourierCoeff f {i})
    (hcap : ∀ i ∈ A, ∀ t : Finset ι, i ∈ t → fourierCoeff f t ≠ 0 → t.card ≤ d) :
    ∃ z : ℤ, (A.card : ℤ) ≤ z ∧
      (2:ℝ)^d * (∑ i ∈ A, fourierCoeff f {i}) = 2*(z:ℝ) := by
  classical
  have h (i : ι) (hi : i ∈ A) :
      ∃ z : ℤ, (2:ℝ)^d * fourierCoeff f {i} = 2*(z:ℝ) :=
    local_fourier_grid f hf {i} (Finset.singleton_nonempty i) d
      (fun t ht => hcap i hi t (ht (Finset.mem_singleton_self i)))
  obtain ⟨z,hz⟩ := tw_collect A _ h
  have hl := Finset.sum_le_sum (s := A) (f := fun _ => (2:ℝ))
    (g := fun i => (2:ℝ)^d * fourierCoeff f {i}) (fun i hi => by
      obtain ⟨w,hw⟩ := h i hi
      have hp := mul_pos (show (0:ℝ) < 2^d by positivity) (hpos i hi)
      rw [hw] at hp ⊢
      have hw0 : (0:ℝ) < (w:ℝ) := by linarith only [hp]
      have hwpos : (0:ℤ) < w := by exact_mod_cast hw0
      have hw1 : (1:ℝ) ≤ (w:ℝ) := by exact_mod_cast (show (1:ℤ) ≤ w by omega)
      linarith only [hw1])
  rw [hz] at hl
  simp only [Finset.sum_const, nsmul_eq_mul] at hl
  refine ⟨z, ?_, by rwa [Finset.mul_sum]⟩
  exact_mod_cast (show (A.card : ℝ) ≤ (z:ℝ) by linarith only [hl])
```
