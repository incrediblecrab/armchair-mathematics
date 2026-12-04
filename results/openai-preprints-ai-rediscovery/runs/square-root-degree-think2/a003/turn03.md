```lean
namespace ActiveOddMask

variable {ι : Type*} [Fintype ι]

private theorem bias_bound (f : Cube ι → ℝ) (hf : IsBoolean f)
    (b : ι → ℝ) (hb : ∀ i, |b i| ≤ 1) :
    |∑ s : Finset ι, fourierCoeff f s * ∏ i ∈ s, b i| ≤ 1 := by
  classical
  let c : ℝ := Fintype.card (Cube ι)
  have expand (x : Cube ι) : CylinderCharge.density b x =
      ∑ s : Finset ι, (∏ i ∈ s, b i) * character s x := by
    rw [CylinderCharge.density, Finset.prod_one_add]
    simp [character, Finset.prod_mul_distrib]
  have moment : (∑ s : Finset ι, fourierCoeff f s * ∏ i ∈ s, b i) =
      average (fun x => f x * CylinderCharge.density b x) := by
    calc
      _ = ∑ s : Finset ι, c⁻¹ * ∑ x : Cube ι,
            f x * ((∏ i ∈ s, b i) * character s x) := by
        apply Finset.sum_congr rfl
        intro s _
        change (c⁻¹ * ∑ x, f x * character s x) * _ = _
        rw [mul_assoc, Finset.sum_mul]
        congr 1
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [average, c, expand, Finset.mul_sum]
  have mass : average (fun x => CylinderCharge.density b x) = 1 := by
    simpa [character] using CylinderCharge.density_character b (∅ : Finset ι)
  have pos (x : Cube ι) : 0 ≤ CylinderCharge.density b x := by
    unfold CylinderCharge.density
    apply Finset.prod_nonneg
    intro i _
    obtain ⟨lo, hi⟩ := abs_le.mp (hb i)
    cases h : x i <;> simp [sign, h] <;> linarith
  have mono (u v : Cube ι → ℝ) (hu : ∀ x, u x ≤ v x) :
      average u ≤ average v := by
    unfold average
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hu x) (by positivity)
  have low := mono (fun x => -CylinderCharge.density b x)
    (fun x => f x * CylinderCharge.density b x) (by
      intro x
      rcases hf x with h | h <;> simp [h] <;> linarith only [pos x])
  have high := mono (fun x => f x * CylinderCharge.density b x)
    (fun x => CylinderCharge.density b x) (by
      intro x
      rcases hf x with h | h <;> simp [h] <;> linarith only [pos x])
  have negmass : average (fun x => -CylinderCharge.density b x) =
      -(average (fun x => CylinderCharge.density b x)) := by
    simp [average, Finset.sum_neg_distrib]
  rw [negmass, mass] at low
  rw [mass] at high
  exact moment ▸ abs_le.mpr ⟨low, high⟩

/-- Singleton mass exceeding one on `J` requires an odd nonlinear Fourier
mask contained entirely in `J`, not merely a mask intersecting `J`. -/
theorem projection_bound (f : Cube ι → ℝ) (hf : IsBoolean f) (J : Finset ι)
    (vanish : ∀ s : Finset ι, s ⊆ J → 2 ≤ s.card → ¬ Even s.card →
      fourierCoeff f s = 0) :
    (∑ i ∈ J, |fourierCoeff f {i}|) ≤ 1 := by
  classical
  let b (i : ι) : ℝ := if i ∈ J then (if fourierCoeff f {i} < 0 then -1 else 1) else 0
  have hb (i : ι) : |b i| ≤ 1 := by
    dsimp [b]
    split_ifs <;> norm_num
  have p := (abs_le.mp (bias_bound f hf b hb)).2
  have q := (abs_le.mp (bias_bound f hf (fun i => -b i) (by simpa using hb))).1
  let v (s : Finset ι) (u : ι → ℝ) := fourierCoeff f s * ∏ i ∈ s, u i
  have negprod (s : Finset ι) :
      (∏ i ∈ s, -b i) = (-1 : ℝ)^s.card * (∏ i ∈ s, b i) := by
    calc
      _ = ∏ i ∈ s, ((-1 : ℝ) * b i) :=
        Finset.prod_congr rfl fun i _ => (neg_one_mul _).symm
      _ = _ := by simp [Finset.prod_mul_distrib]
  have row (s : Finset ι) :
      v s b - v s (fun i => -b i) =
        ∑ i ∈ J, if s = {i} then 2 * |fourierCoeff f {i}| else 0 := by
    by_cases one : s.card = 1
    · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp one
      by_cases hj : i ∈ J
      · by_cases ht : fourierCoeff f {i} < 0
        · simp [v, b, hj, ht, abs_of_neg ht] <;> ring
        · simp [v, b, hj, ht, abs_of_nonneg (le_of_not_gt ht)] <;> ring
      · simp [v, b, hj]
    · have ns (i : ι) : s ≠ {i} := by
        intro h
        simp [h] at one
      simp only [ns, if_false, Finset.sum_const_zero, v, negprod]
      by_cases even : Even s.card
      · simp [even.neg_one_pow]
      · by_cases sub : s ⊆ J
        · have nz : s.card ≠ 0 := by
            intro hz
            exact even (hz ▸ (show Even (0 : ℕ) from ⟨0, rfl⟩))
          simp [vanish s sub (by omega) even]
        · obtain ⟨i, hi, hj⟩ : ∃ i ∈ s, i ∉ J := by
            by_contra! hall
            exact sub (fun i hi => hall i hi)
          have zero : (∏ j ∈ s, b j) = 0 :=
            Finset.prod_eq_zero hi (by simp [b, hj])
          simp [zero]
  have diff : (∑ s : Finset ι, v s b) - (∑ s : Finset ι, v s (fun i => -b i)) =
      2 * ∑ i ∈ J, |fourierCoeff f {i}| := by
    rw [← Finset.sum_sub_distrib]
    simp only [row]
    rw [Finset.sum_comm]
    simp [Finset.mul_sum]
  change (∑ s : Finset ι, v s b) ≤ 1 at p
  change -1 ≤ ∑ s : Finset ι, v s (fun i => -b i) at q
  linarith only [p, q, diff]

/-- A granularity criterion for *all* weighted tests. For example, take `m = 5`:
if no odd nonlinear mask on active singleton coordinates has size below five,
a singleton excess of at most twice the minimum nonzero coefficient cannot
give a weighted counterexample. No restriction is imposed on the even spectrum. -/
theorem small_excess_weighted (f : Cube ι → ℝ) (hf : IsBoolean f)
    (η : ℝ) (hη : 0 ≤ η) (m : ℕ)
    (gran : ∀ i, fourierCoeff f {i} ≠ 0 → η ≤ |fourierCoeff f {i}|)
    (size : ∀ s : Finset ι, (∀ i ∈ s, fourierCoeff f {i} ≠ 0) →
      2 ≤ s.card → ¬ Even s.card → fourierCoeff f s ≠ 0 → m ≤ s.card)
    (excess : (∑ i, |fourierCoeff f {i}|) ≤ 1 + η * (((m : ℝ) - 1) / 2))
    (r : ι → ℝ)
    (cap : ∀ s, fourierCoeff f s ≠ 0 → (∑ i ∈ s, r i ^ 2) ≤ 1) :
    (∑ i, |fourierCoeff f {i}| * |r i|) ≤ 1 := by
  classical
  let a (i : ι) := |fourierCoeff f {i}|
  let J := Finset.univ.filter (fun i : ι => fourierCoeff f {i} ≠ 0)
  have mem (i : ι) : i ∈ J ↔ fourierCoeff f {i} ≠ 0 := by simp [J]
  have single (i : ι) (hi : i ∈ J) : |r i| ≤ 1 := by
    have h : r i ^ 2 ≤ 1 := by simpa using cap {i} ((mem i).mp hi)
    nlinarith only [h, sq_abs (r i), sq_nonneg (|r i| - 1)]
  have nonneg (i : ι) : 0 ≤ a i * (1 - |r i|) := by
    by_cases hi : i ∈ J
    · exact mul_nonneg (abs_nonneg _) (sub_nonneg.mpr (single i hi))
    · have hz : fourierCoeff f {i} = 0 := by simpa [mem] using hi
      simp [a, hz]
  have total : (∑ i, a i * |r i|) + (∑ i, a i * (1 - |r i|)) = ∑ i, a i := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∑ i, a i * |r i|) ≤ 1
  by_cases small : (∑ i, a i) ≤ 1
  · have h := Finset.sum_nonneg (s := Finset.univ) (fun i _ => nonneg i)
    linarith only [total, small, h]
  have sumJ : (∑ i ∈ J, a i) = ∑ i, a i := by
    apply Finset.sum_subset (Finset.subset_univ J)
    intro i _ hi
    have hz : fourierCoeff f {i} = 0 := by simpa [mem] using hi
    simp [a, hz]
  obtain ⟨s, sub, two, odd, nz⟩ : ∃ s : Finset ι, s ⊆ J ∧ 2 ≤ s.card ∧
      ¬ Even s.card ∧ fourierCoeff f s ≠ 0 := by
    by_contra hn
    have h := projection_bound f hf J (by
      intro s sub two odd
      by_contra nz
      exact hn ⟨s, sub, two, odd, nz⟩)
    exact small (sumJ ▸ h)
  have card : (m : ℝ) ≤ s.card := by
    exact_mod_cast size s (fun i hi => (mem i).mp (sub hi)) two odd nz
  have pt (i : ι) : 2 * |r i| ≤ r i ^ 2 + 1 := by
    nlinarith only [sq_abs (r i), sq_nonneg (|r i| - 1)]
  have len : ((m : ℝ) - 1) / 2 ≤ ∑ i ∈ s, (1 - |r i|) := by
    have h := Finset.sum_le_sum (s := s) (fun i _ => pt i)
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, mul_one] at h
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith only [h, card, cap s nz]
  have loss : η * (((m : ℝ) - 1) / 2) ≤ ∑ i, a i * (1 - |r i|) := by
    calc
      _ ≤ η * ∑ i ∈ s, (1 - |r i|) := mul_le_mul_of_nonneg_left len hη
      _ = ∑ i ∈ s, η * (1 - |r i|) := Finset.mul_sum ..
      _ ≤ ∑ i ∈ s, a i * (1 - |r i|) := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_right (gran i ((mem i).mp (sub hi)))
          (sub_nonneg.mpr (single i (sub hi)))
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i _ _ => nonneg i)
  change (∑ i, a i) ≤ _ at excess
  linarith only [total, loss, excess]

end ActiveOddMask
```
