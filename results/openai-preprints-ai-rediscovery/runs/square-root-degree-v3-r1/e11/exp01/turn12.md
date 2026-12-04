```lean
namespace BernsteinGranularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem inversion (f : Cube ι → ℝ) (x : Cube ι) :
    (∑ s, fourierCoeff f s * character s x) = f x := by
  classical
  have kernel (y : Cube ι) :
      (∑ s : Finset ι, character s y * character s x) =
        if y = x then (2 : ℝ)^Fintype.card ι else 0 := by
    calc
      _ = ∏ i : ι, (1 + sign (y i) * sign (x i)) := by
        rw [Finset.prod_one_add]
        simp [character, Finset.prod_mul_distrib]
      _ = _ := by
        split_ifs with h
        · subst y
          have one (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
            cases hi : x i <;> norm_num [sign, hi]
          simp [one]
        · obtain ⟨i, hi⟩ : ∃ i, y i ≠ x i := by
            by_contra! e
            exact h (funext e)
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          cases hy : y i <;> cases hx : x i <;> simp_all [sign]
  have hc : (Fintype.card (Cube ι) : ℝ) = 2^Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  unfold fourierCoeff average
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, kernel]
  simp [mul_ite, hc, mul_comm, mul_left_comm, mul_assoc]

def upper (a : Finset ι → ℝ) (t : Finset ι) : ℝ :=
  ∑ s, if t ⊆ s then a s else 0

private theorem faceKernel (s t : Finset ι) :
    (∑ u ∈ t.powerset, (-1 : ℝ)^u.card * character s (QuarticSV.point u)) =
      if t ⊆ s then (2 : ℝ)^t.card else 0 := by
  classical
  let v (i : ι) : ℝ := if i ∈ s then 1 else -1
  have term (u : Finset ι) :
      (-1 : ℝ)^u.card * character s (QuarticSV.point u) = ∏ i ∈ u, v i := by
    have ch : character s (QuarticSV.point u) = ∏ i ∈ u, (if i ∈ s then (-1 : ℝ) else 1) := by
      unfold character
      calc
        _ = ∏ i ∈ s ∩ u, (-1 : ℝ) := by
          rw [← Finset.prod_filter]
          simp [sign, QuarticSV.point, Finset.filter_mem_eq_inter]
        _ = _ := by
          rw [← Finset.prod_filter]
          simp [Finset.filter_mem_eq_inter, Finset.inter_comm]
    rw [ch, ← Finset.prod_const (s := u) (b := (-1 : ℝ)), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> norm_num [v, h]
  rw [show (∑ u ∈ t.powerset, (-1 : ℝ)^u.card * character s (QuarticSV.point u)) =
      ∏ i ∈ t, (1 + v i) by simpa only [term] using (Finset.prod_one_add t v).symm]
  split_ifs with h
  · calc
      _ = ∏ _i ∈ t, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        norm_num [v, h hi]
      _ = _ := by simp
  · obtain ⟨i, hit, his⟩ := Finset.not_subset.mp h
    exact Finset.prod_eq_zero hit (by simp [v, his])

theorem scaled_upper (g : Cube ι → ℤ) (t : Finset ι) :
    ∃ z : ℤ, (z : ℝ) =
      2^t.card * upper (fourierCoeff (fun x => (g x : ℝ))) t := by
  classical
  let f : Cube ι → ℝ := fun x => g x
  refine ⟨∑ u ∈ t.powerset, (-1 : ℤ)^u.card * g (QuarticSV.point u), ?_⟩
  push_cast
  change (∑ u ∈ t.powerset, (-1 : ℝ)^u.card * f (QuarticSV.point u)) = _
  calc
    _ = ∑ u ∈ t.powerset, ∑ s : Finset ι, fourierCoeff f s *
        ((-1 : ℝ)^u.card * character s (QuarticSV.point u)) := by
      apply Finset.sum_congr rfl
      intro u _
      rw [← inversion f (QuarticSV.point u), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ s : Finset ι, fourierCoeff f s *
        (if t ⊆ s then (2 : ℝ)^t.card else 0) := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, faceKernel]
    _ = _ := by
      unfold upper
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      split_ifs <;> ring

end BernsteinGranularity
```
