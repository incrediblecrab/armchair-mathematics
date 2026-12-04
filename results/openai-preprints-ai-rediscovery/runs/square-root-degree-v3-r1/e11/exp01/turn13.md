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
  unfold fourierCoeff average
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, kernel]
  simp [mul_ite, mul_comm, Cube, Fintype.card_pi]

def upper (a : Finset ι → ℝ) (t : Finset ι) : ℝ :=
  ∑ s, if t ⊆ s then a s else 0

private theorem faceKernel (s t : Finset ι) :
    (∑ u ∈ t.powerset, (-1 : ℝ)^u.card * character s (QuarticSV.point u)) =
      if t ⊆ s then (2 : ℝ)^t.card else 0 := by
  classical
  let v (i : ι) : ℝ := if i ∈ s then 1 else -1
  have term (u : Finset ι) :
      (-1 : ℝ)^u.card * character s (QuarticSV.point u) = ∏ i ∈ u, v i := by
    have bit (i : ι) : sign (QuarticSV.point u i) =
        (if i ∈ u then (-1 : ℝ) else 1) := by
      by_cases h : i ∈ u <;> simp [sign, QuarticSV.point, h]
    have ch : character s (QuarticSV.point u) = ∏ i ∈ u, (if i ∈ s then (-1 : ℝ) else 1) := by
      simp only [character, bit, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
        Finset.inter_comm s u]
    rw [ch, ← Finset.prod_const (s := u) (b := (-1 : ℝ)), ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    by_cases h : i ∈ s <;> norm_num [v, h]
  rw [show (∑ u ∈ t.powerset, (-1 : ℝ)^u.card * character s (QuarticSV.point u)) =
      ∏ i ∈ t, (1 + v i) by rw [Finset.prod_one_add]; simp only [term]]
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

private theorem mem_of_upper_mem (R : Subring ℝ) (c : Finset ι → ℝ)
    (hu : ∀ s, upper c s ∈ R) (s : Finset ι) : c s ∈ R := by
  classical
  induction m : Fintype.card ι - s.card using Nat.strong_induction_on generalizing s with
  | ind m ih =>
    let T := Finset.univ.filter (fun t : Finset ι => s ⊆ t)
    have hs : s ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ h => h⟩
    have hall : (∑ t ∈ T, c t) ∈ R := by
      simpa only [T, Finset.sum_filter, upper] using hu s
    have he : (∑ t ∈ T.erase s, c t) ∈ R := by
      apply R.sum_mem
      intro t ht
      obtain ⟨hne, ht'⟩ := Finset.mem_erase.mp ht
      have hsub : s ⊆ t := (Finset.mem_filter.mp ht').2
      have hlt : s.card < t.card := Finset.card_lt_card (lt_of_le_of_ne hsub hne.symm)
      have hle := Finset.card_le_univ t
      exact ih (Fintype.card ι - t.card) (by omega) t rfl
    have H := R.sub_mem hall he
    rw [← Finset.sum_erase_add T c hs] at H
    simpa using H

theorem integral_spectrum (g : Cube ι → ℤ) (d : ℕ)
    (hd : fourierDegree (fun x => (g x : ℝ)) ≤ d) (s : Finset ι) :
    ∃ z : ℤ, (z : ℝ) = 2^d * fourierCoeff (fun x => (g x : ℝ)) s := by
  classical
  let f : Cube ι → ℝ := fun x => g x
  let R : Subring ℝ := (Int.castRingHom ℝ).range
  change 2^d * fourierCoeff f s ∈ R
  apply mem_of_upper_mem R (fun t => 2^d * fourierCoeff f t) _ s
  intro u
  have scale : upper (fun t => 2^d * fourierCoeff f t) u =
      2^d * upper (fourierCoeff f) u := by
    simp only [upper, Finset.mul_sum, mul_ite, mul_zero]
  rw [scale]
  by_cases h : u.card ≤ d
  · obtain ⟨z, hz⟩ := scaled_upper g u
    change ∃ w : ℤ, (w : ℝ) = _
    refine ⟨2^(d-u.card) * z, ?_⟩
    push_cast
    change (2 : ℝ)^(d-u.card) * (z : ℝ) = _
    rw [hz, ← mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  · have zero : upper (fourierCoeff f) u = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with hsub
      · by_contra hn
        have key : t.card ≤ fourierDegree f := by
          unfold fourierDegree
          exact Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
        exact h ((Finset.card_le_card hsub).trans (key.trans hd))
      · rfl
    rw [zero, mul_zero]
    exact R.zero_mem

end BernsteinGranularity
```
