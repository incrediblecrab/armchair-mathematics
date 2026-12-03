```lean
namespace FixedResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def law (m : ℝ) (b : Bool) : ℝ := (1 + m * sign b) / 2

noncomputable def expect (m : ℝ) (f : Cube ι → ℝ) : ℝ :=
  ∑ x, (∏ i, law m (x i)) * f x

noncomputable def factor (s : Finset ι) (j : ι) (b : Bool) : ℝ :=
  if j ∈ s then sign b else 1

noncomputable def mark (m : ℝ) (i j : ι) (b : Bool) : ℝ :=
  if j = i then sign b - m else 1

theorem tensor (m : ℝ) (u : ι → Bool → ℝ) :
    expect m (fun x => ∏ i, u i (x i)) = ∏ i, ∑ b, law m b * u i b := by
  classical
  simpa only [expect, Finset.prod_mul_distrib] using
    (Fintype.prod_sum (fun (i : ι) (b : Bool) => law m b * u i b)).symm

theorem prod_factor (s : Finset ι) (x : Cube ι) :
    ∏ j, factor s j (x j) = character s x := by
  classical
  simp [factor, character, Finset.prod_ite]

theorem prod_mark (m : ℝ) (i : ι) (x : Cube ι) :
    ∏ j, mark m i j (x j) = sign (x i) - m := by
  classical
  simp [mark]

theorem char_mean (m : ℝ) (s : Finset ι) :
    expect m (character s) = m^s.card := by
  classical
  have h (j : ι) : ∑ b, law m b * factor s j b = if j ∈ s then m else 1 := by
    by_cases hj : j ∈ s <;> simp [Fintype.sum_bool, law, sign, factor, hj] <;> ring
  simpa [prod_factor, h, Finset.prod_ite] using tensor m (factor s)

theorem char_score (m : ℝ) (s : Finset ι) (i : ι) :
    expect m (fun x => character s x * (sign (x i) - m)) =
      (1-m^2) * (if i ∈ s then m^(s.card-1) else 0) := by
  classical
  let c := if i ∈ s then 1-m^2 else 0
  have h (j : ι) : ∑ b, law m b * (factor s j b * mark m i j b) =
      (if j ∈ s.erase i then m else 1) * (if j = i then c else 1) := by
    by_cases e : j = i
    · subst j
      by_cases hi : i ∈ s <;> simp [Fintype.sum_bool, law, factor, mark, sign, c, hi] <;> ring
    · by_cases hj : j ∈ s <;> simp [Fintype.sum_bool, law, factor, mark, sign, e, hj] <;> ring
  calc
    _ = ∏ j, ∑ b, law m b * (factor s j b * mark m i j b) := by
      simpa only [Finset.prod_mul_distrib, prod_factor, prod_mark] using
        tensor m (fun j b => factor s j b * mark m i j b)
    _ = m^(s.erase i).card * c := by simp [h, Finset.prod_mul_distrib, Finset.prod_ite]
    _ = _ := by by_cases hi : i ∈ s <;> simp [c, hi, Finset.card_erase_of_mem, mul_comm]

theorem fourier_kernel (x y : Cube ι) :
    ∑ s : Finset ι, character s x * character s y =
      if x = y then (2:ℝ)^Fintype.card ι else 0 := by
  classical
  calc
    _ = ∑ s ∈ (Finset.univ : Finset ι).powerset, ∏ i ∈ s, (sign (x i) * sign (y i)) := by
      simp [character, Finset.prod_mul_distrib]
    _ = ∏ i, (1 + sign (x i) * sign (y i)) := by rw [Finset.prod_one_add]
    _ = _ := by
      split_ifs with h
      · subst y
        have h1 (i : ι) : 1 + sign (x i) * sign (x i) = 2 := by
          cases x i <;> norm_num [sign]
        simp [h1]
      · have ne : ∃ i, x i ≠ y i := by
          by_contra! e
          exact h (funext e)
        obtain ⟨i, hi⟩ := ne
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        cases hx : x i <;> cases hy : y i <;> simp [hx,hy,sign] at hi ⊢

theorem fourier_reconstruct (f : Cube ι → ℝ) (x : Cube ι) :
    ∑ s, fourierCoeff f s * character s x = f x := by
  classical
  have hc : (Fintype.card (Cube ι) : ℝ) = (2:ℝ)^Fintype.card ι := by
    simp [Cube, Fintype.card_pi]
  unfold fourierCoeff average
  simp only [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, fourier_kernel]
  simp [hc, mul_ite]

end FixedResponse
```
