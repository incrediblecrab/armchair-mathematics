```lean
namespace FoldWalsh

theorem kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  classical
  have H := Finset.prod_one_add (f := fun i => sign (x i) * sign (y i)) (Finset.univ : Finset ι)
  simp only [Finset.powerset_univ, Finset.prod_mul_distrib] at H
  unfold character
  rw [← H]
  have h (i : ι) : 1 + sign (x i) * sign (y i) = if x i = y i then (2 : ℝ) else 0 := by
    cases hx : x i <;> cases hy : y i <;> norm_num [sign]
  simp_rw [h]
  rw [Finset.prod_ite_zero]
  by_cases he : x = y
  · subst y
    simp [Cube, Fintype.card_pi]
  · have hn : ¬ (∀ i ∈ (Finset.univ : Finset ι), x i = y i) :=
      fun H => he (funext fun i => H i (Finset.mem_univ _))
    simp [hn, he]

theorem inversion {ι : Type*} [Fintype ι] (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s : Finset ι, fourierCoeff f s * character s x = f x := by
  classical
  unfold fourierCoeff average
  calc
    _ = (Fintype.card (Cube ι) : ℝ)⁻¹ *
        ∑ y, f y * ∑ s : Finset ι, character s y * character s x := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = f x := by
      simp_rw [kernel, mul_ite, mul_zero]
      rw [Finset.sum_ite_eq']
      simp [Fintype.card_ne_zero, mul_left_comm]

def point {ι : Type*} [DecidableEq ι] (t : Finset ι) : Cube ι := fun i => decide (i ∈ t)

noncomputable def diff {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : Cube ι → ℝ) : ℝ :=
  ∑ t ∈ s.powerset, (-1 : ℝ)^t.card * f (point t)

theorem char_point {ι : Type*} [DecidableEq ι] (z t : Finset ι) :
    character z (point t) = ∏ i ∈ t, if i ∈ z then (-1 : ℝ) else 1 := by
  simp [character, point, sign, Finset.prod_ite_mem, Finset.inter_comm]

theorem diff_char {ι : Type*} [DecidableEq ι] (s z : Finset ι) :
    diff s (character z) = if s ⊆ z then (2 : ℝ)^s.card else 0 := by
  calc
    _ = ∑ t ∈ s.powerset, ∏ i ∈ t, (if i ∈ z then 1 else -1 : ℝ) := by
      unfold diff
      apply Finset.sum_congr rfl
      intro t _
      rw [char_point, ← Finset.prod_const (s := t) (-1 : ℝ), ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ z <;> norm_num [hi]
    _ = ∏ i ∈ s, (1 + (if i ∈ z then 1 else -1 : ℝ)) := (Finset.prod_one_add s).symm
    _ = ∏ i ∈ s, if i ∈ z then (2 : ℝ) else 0 := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i ∈ z <;> norm_num [hi]
    _ = _ := by
      rw [Finset.prod_ite_zero, Finset.prod_const]
      rfl

theorem diff_spectral {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (f : Cube ι → ℝ) :
    diff s f = 2^s.card * ∑ z : Finset ι with s ⊆ z, fourierCoeff f z := by
  calc
    _ = ∑ t ∈ s.powerset, (-1 : ℝ)^t.card *
        ∑ z : Finset ι, fourierCoeff f z * character z (point t) := by simp_rw [inversion]; rfl
    _ = ∑ z : Finset ι, fourierCoeff f z * diff s (character z) := by
      simp_rw [diff, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro z _
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by
      simp_rw [diff_char, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : s ⊆ z <;> simp [h, mul_comm]

theorem diff_even {ι : Type*} [DecidableEq ι] (s : Finset ι) (hs : s.Nonempty)
    (f : Cube ι → ℝ) (hf : IsBoolean f) : ∃ z : ℤ, diff s f = 2*(z : ℝ) := by
  classical
  let q (t : Finset ι) : ℤ := if f (point t) = -1 then -1 else 0
  have hq (t : Finset ι) : f (point t) = 2*(q t : ℝ)+1 := by
    rcases hf (point t) with hh | hh <;> norm_num [q, hh]
  have hz : ∑ t ∈ s.powerset, (-1 : ℝ)^t.card = 0 := by
    simpa [diff, character, hs.ne_empty] using diff_char s (∅ : Finset ι)
  refine ⟨∑ t ∈ s.powerset, (-1 : ℤ)^t.card * q t, ?_⟩
  unfold diff
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
  rw [Finset.mul_sum]
  calc
    _ = ∑ t ∈ s.powerset, (2*((-1 : ℝ)^t.card*(q t : ℝ)) + (-1 : ℝ)^t.card) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [hq]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, hz, add_zero]

end FoldWalsh
```
