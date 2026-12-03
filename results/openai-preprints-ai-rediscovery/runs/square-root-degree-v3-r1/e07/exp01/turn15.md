```lean
namespace ProjectedOddCut

private theorem int_le_sq (a : ℤ) : a ≤ a^2 := by
  by_cases h : a ≤ 0
  · exact h.trans (sq_nonneg _)
  · have h' : 0 ≤ a - 1 := by omega
    nlinarith only [mul_nonneg (le_of_not_ge h) h']

theorem projected_charge {α : Type*} [Fintype α] (p : α → ℤ)
    (mass : ∑ i, p i = 1) (A B : Finset α) (sub : A ⊆ B)
    (minor : ∑ i ∈ B, p i ≤ 0) :
    |∑ i ∈ A, p i| ≤ 2 * ((∑ i, p i ^ 2) - 1) := by
  classical
  have base : 1 ≤ ∑ i, p i ^ 2 := by
    rw [← mass]
    exact Finset.sum_le_sum fun i _ => int_le_sq _
  by_cases hz : (∑ i ∈ A, p i) = 0
  · rw [hz, abs_zero]
    omega
  have hn : ∃ i, p i < 0 := by
    by_contra! h
    have h₀ : 0 ≤ ∑ i ∈ A, p i := Finset.sum_nonneg fun i _ => h i
    have h₁ : ∑ i ∈ A, p i ≤ ∑ i ∈ B, p i :=
      Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => h i)
    omega
  obtain ⟨i, hi⟩ := hn
  have strict : (∑ j, p j) < ∑ j, p j ^ 2 :=
    Finset.sum_lt_sum (fun j _ => int_le_sq _)
      ⟨i, Finset.mem_univ _, lt_of_lt_of_le hi (sq_nonneg _)⟩
  rw [mass] at strict
  have small : (∑ j ∈ A, p j ^ 2) ≤ ∑ j, p j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
      (fun j _ _ => sq_nonneg _)
  have upper : (∑ j ∈ A, p j) ≤ ∑ j ∈ A, p j ^ 2 :=
    Finset.sum_le_sum fun j _ => int_le_sq _
  have lower : (∑ j ∈ A, -p j) ≤ ∑ j ∈ A, p j ^ 2 := by
    apply Finset.sum_le_sum
    intro j _
    simpa using int_le_sq (-p j)
  rw [Finset.sum_neg_distrib] at lower
  exact abs_le.mpr ⟨by omega, by omega⟩

theorem reconstruction {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    (w slack : Ω → ℝ) (hw : ∀ o, 0 ≤ w o) (hs : ∀ o, 0 ≤ slack o)
    (hit : Finset ι → Ω → Bool) (mu delta : Finset ι → ℝ) (K : ℝ)
    (coef : ∀ s, s.Nonempty → |delta s| ≤
      K * ∑ o, w o * (if hit s o then 1 else 0))
    (charge : ∀ s, s.Nonempty → ∀ o, hit s o = true → |mu s| ≤ 2 * slack o)
    (hK : 0 ≤ K) :
    |∑ s ∈ (Finset.univ : Finset (Finset ι)).erase ∅, mu s * delta s| ≤
      ((Finset.univ : Finset (Finset ι)).erase ∅).card *
        (2*K * ∑ o, w o * slack o) := by
  classical
  let F := (Finset.univ : Finset (Finset ι)).erase ∅
  have one (s : Finset ι) (h : s ∈ F) :
      |mu s * delta s| ≤ 2*K * ∑ o, w o * slack o := by
    have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp h).1
    rw [abs_mul]
    calc
      _ ≤ |mu s| * (K * ∑ o, w o * (if hit s o then 1 else 0)) :=
        mul_le_mul_of_nonneg_left (coef s hn) (abs_nonneg _)
      _ = K * ∑ o, w o * ((if hit s o then 1 else 0) * |mu s|) := by
        simp only [← mul_assoc, ← Finset.sum_mul]
        ring
      _ ≤ K * ∑ o, w o * (2 * slack o) := by
        apply mul_le_mul_of_nonneg_left _ hK
        apply Finset.sum_le_sum
        intro o _
        apply mul_le_mul_of_nonneg_left _ (hw o)
        cases ho : hit s o with
        | false => simpa using (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hs o))
        | true => simpa using charge s hn o ho
      _ = _ := by
        simp only [mul_left_comm (w _) 2, ← Finset.mul_sum]
        ring
  calc
    _ ≤ ∑ s ∈ F, |mu s * delta s| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _s ∈ F, (2*K * ∑ o, w o * slack o) :=
      Finset.sum_le_sum fun s h => one s h
    _ = _ := by simp

-- raw is the squared norm of the signed lift sum; root is its scalar
-- projection on the unit lift of the signed-majority base point.
theorem mixture_repair {raw root coll L : ℝ} (hL : 0 ≤ L)
    (proj : 2*root-1 ≤ raw) (err : |root-1| ≤ L*(coll-1)) :
    1 ≤ (raw + 2*L*coll)/(1+2*L) := by
  rw [le_div_iff₀ (by positivity)]
  have he := (abs_le.mp err).1
  linarith

end ProjectedOddCut
```
