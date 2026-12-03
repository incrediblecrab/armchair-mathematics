```lean
namespace HashCutBarrier

private theorem int_le_sq (a : ℤ) : a ≤ a^2 := by
  by_cases h : a ≤ 0
  · exact h.trans (sq_nonneg _)
  · have h' : 0 ≤ a-1 := by omega
    nlinarith only [mul_nonneg (le_of_not_ge h) h']

-- A projected cell vector p has integer entries and total mass 1.
-- Its excess squared norm controls *every* subevent of a minority side.
theorem minority_charge {α : Type*} [Fintype α] (p : α → ℤ)
    (mass : ∑ i, p i = 1) (A B : Finset α) (sub : A ⊆ B)
    (minor : ∑ i ∈ B, p i ≤ 0) :
    2 * |∑ i ∈ A, p i| ≤ (∑ i, p i ^ 2) - 1 := by
  classical
  have neg (T : Finset α) : -2 * (∑ i ∈ T, p i) ≤ (∑ i, p i^2)-1 := by
    have h₁ : (∑ i ∈ T, (-2)*p i) ≤ ∑ i ∈ T, (p i^2-p i) := by
      apply Finset.sum_le_sum
      intro i _
      nlinarith only [int_le_sq (-p i)]
    have h₂ : (∑ i ∈ T, (p i^2-p i)) ≤ ∑ i, (p i^2-p i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
        (fun i _ _ => sub_nonneg.mpr (int_le_sq _))
    rw [← Finset.mul_sum] at h₁
    rw [Finset.sum_sub_distrib, mass] at h₂
    linarith
  have splitMass : (∑ i ∈ B \ A, p i) + (∑ i ∈ A, p i) = ∑ i ∈ B, p i :=
    Finset.sum_sdiff sub
  by_cases h : 0 ≤ ∑ i ∈ A, p i
  · rw [abs_of_nonneg h]
    linarith only [neg (B \ A), splitMass, minor]
  · rw [abs_of_neg (lt_of_not_ge h)]
    linarith only [neg A]

-- F indexes the nonconstant terms in the Newton expansion about the
-- point specified by the signed coordinate majorities of the cut.
theorem hash_repair {α Ω : Type*} [Fintype Ω] (F : Finset α)
    (w slack : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hs : ∀ o, 0 ≤ slack o)
    (hit : α → Ω → Bool) (mu delta : α → ℝ) (K raw : ℝ) (hK : 0 ≤ K)
    (coef : ∀ s ∈ F, |delta s| ≤ K * ∑ o, w o * (if hit s o then 1 else 0))
    (charge : ∀ s ∈ F, ∀ o, hit s o = true → 2 * |mu s| ≤ slack o)
    (projection : 1 + 2*(∑ s ∈ F, mu s * delta s) ≤ raw) :
    1 ≤ (raw + (F.card : ℝ)*K*(1+∑ o, w o*slack o)) /
      (1+(F.card : ℝ)*K) := by
  classical
  have one (s : α) (h : s ∈ F) :
      2 * |mu s * delta s| ≤ K * ∑ o, w o * slack o := by
    rw [abs_mul, ← mul_assoc]
    calc
      _ ≤ (2*|mu s|) * (K * ∑ o, w o * (if hit s o then 1 else 0)) :=
        mul_le_mul_of_nonneg_left (coef s h) (by positivity)
      _ = K * ∑ o, w o * ((if hit s o then 1 else 0) * (2*|mu s|)) := by
        simp only [← mul_assoc, ← Finset.sum_mul]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply Finset.sum_le_sum
        intro o _
        apply mul_le_mul_of_nonneg_left _ (hw o)
        cases ho : hit s o with
        | false => simpa using hs o
        | true => simpa using charge s h o ho
  have total : -2*(∑ s ∈ F, mu s * delta s) ≤
      (F.card : ℝ)*(K * ∑ o, w o * slack o) := by
    rw [Finset.mul_sum, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro s h
    linarith only [one s h, neg_abs_le (mu s * delta s)]
  rw [le_div_iff₀ (by positivity)]
  nlinarith only [projection, total]

end HashCutBarrier
```
