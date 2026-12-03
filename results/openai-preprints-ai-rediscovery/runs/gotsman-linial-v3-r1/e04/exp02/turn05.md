```lean
noncomputable def lxWt {X : Type*} [Fintype X] (p : X → ℝ) : ℕ := by
  classical
  exact ∑ x, if p x = 0 then 0 else 1

theorem lxWt_sub {X : Type*} [Fintype X] (p q : X → ℝ) :
    lxWt (fun x => p x - q x) ≤ lxWt p + lxWt q := by
  classical
  unfold lxWt
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  split_ifs <;> simp_all

-- On a singleton fiber, the ratio of adjacent to top Walsh moments
-- recovers the missing coordinate of the unique supported point.
theorem lxSingleton_moment {X : Type*} [Fintype X]
    (p χ e : X → ℝ) (z : X) (hz : ∀ x, x ≠ z → p x = 0) :
    (∑ x, p x * χ x * e x) = (∑ x, p x * χ x) * e z := by
  classical
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : x = z
  · rw [h]
  · simp [hz x h]

-- If an affine selector has two live coefficients, every corresponding
-- square has at least one vertex where it fails to be a sign.
theorem lxSelector_square (u v w : ℝ) (hv : v ≠ 0) (hw : w ≠ 0) :
    ¬ ((u+v+w)^2 = 1 ∧ (u+v-w)^2 = 1 ∧
       (u-v+w)^2 = 1 ∧ (u-v-w)^2 = 1) := by
  rintro ⟨h₁,h₂,h₃,h₄⟩
  apply mul_ne_zero hv hw
  nlinarith only [h₁,h₂,h₃,h₄]

-- Under a strict 5/4 weight budget, any selector that is correct on
-- singleton fibers and would fail on at least 1/4 if non-Boolean is Boolean.
theorem lxGap_selector {X Y : Type*} [Fintype X] [Fintype Y]
    (p : Y → X → ℝ) (a : Y → ℝ)
    (hp : ∀ y, 1 ≤ lxWt (p y))
    (hs : ∀ y, lxWt (p y) = 1 → (a y)^2 = 1)
    (hdetect : (∃ y, (a y)^2 ≠ 1) →
      Fintype.card Y ≤ 4 * ∑ y, (if (a y)^2 = 1 then 0 else 1 : ℕ))
    (hsmall : 4 * (∑ y, lxWt (p y)) < 5 * Fintype.card Y) :
    ∀ y, (a y)^2 = 1 := by
  classical
  have row (y : Y) :
      (if (a y)^2 = 1 then 0 else 1 : ℕ) + 1 ≤ lxWt (p y) := by
    by_cases h : (a y)^2 = 1
    · simpa [h] using hp y
    · have hne : lxWt (p y) ≠ 1 := fun e => h (hs y e)
      have := hp y
      simp only [if_neg h]
      omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun (y : Y) _ => row y)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one] at total
  intro y
  by_contra h
  have bad := hdetect ⟨y,h⟩
  omega

-- Round to the unique-point model predicted by the selectors. On a
-- fiber of weight k >= 2 the error has weight at most k+1 <= 3(k-1).
theorem lxGap_round {X Y : Type*} [Fintype X] [Fintype Y]
    (p q : Y → X → ℝ)
    (hp : ∀ y, 1 ≤ lxWt (p y)) (hq : ∀ y, lxWt (q y) = 1)
    (hmatch : ∀ y, lxWt (p y) = 1 → p y = q y)
    (hmin : p ≠ q → Fintype.card Y ≤ ∑ y, lxWt (fun x => p y x - q y x))
    (hsmall : 3 * (∑ y, lxWt (p y)) < 4 * Fintype.card Y) :
    p = q := by
  classical
  have row (y : Y) :
      lxWt (fun x => p y x - q y x) + 3 ≤ 3 * lxWt (p y) := by
    by_cases h : lxWt (p y) = 1
    · have hz : lxWt (fun x => p y x - q y x) = 0 := by
        simp [hmatch y h, lxWt]
      omega
    · have hle := lxWt_sub (p y) (q y)
      have h₁ := hp y
      rw [hq y] at hle
      omega
  have total := Finset.sum_le_sum (s := Finset.univ) (fun (y : Y) _ => row y)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at total
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  by_contra hn
  have bad := hmin hn
  omega
```
