```lean
-- S counts nonzeros in the pair of top fibers. D counts nonzeros of
-- their difference. For a coordinate absent from the next-to-top
-- coefficients, each nonempty difference fiber has at least four points.
theorem scDerivativeSlack {Y : Type*} [Fintype Y] (S D : Y → ℝ)
    (hs : ∀ y, 2 ≤ S y) (hd : ∀ y, D y ≤ S y)
    (hgap : ∀ y, D y = 0 ∨ 4 ≤ D y) :
    (∑ y, D y) + 4 * (Fintype.card Y : ℝ) ≤ 2 * ∑ y, S y := by
  have hp (y : Y) : D y + 4 ≤ 2 * S y := by
    rcases hgap y with h | h <;> linarith only [h, hs y, hd y]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hp y)
  simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← Finset.mul_sum, mul_comm (Fintype.card Y : ℝ) 4] using h

-- If the original polynomial has density at most (2-δ) times
-- minimum, the derivative has density at most (2-2δ) times its
-- degree-(d-1) minimum. This gives induction on deficit, not degree.
theorem scDoubleDeficit {Y : Type*} [Fintype Y] (S D : Y → ℝ) (δ : ℝ)
    (hs : ∀ y, 2 ≤ S y) (hd : ∀ y, D y ≤ S y)
    (hgap : ∀ y, D y = 0 ∨ 4 ≤ D y)
    (hmax : ∑ y, S y ≤ 2*(2-δ)*(Fintype.card Y : ℝ)) :
    ∑ y, D y ≤ 2*(2-2*δ)*(Fintype.card Y : ℝ) := by
  linarith only [scDerivativeSlack S D hs hd hgap, hmax]

theorem scBudgetRigidity {Y : Type*} [Fintype Y] (S D : Y → ℤ)
    (hs : ∀ y, 2 ≤ S y) (hd : ∀ y, D y ≤ S y)
    (hgap : ∀ y, D y = 0 ∨ 4 ≤ D y)
    (hmin : 2 * (Fintype.card Y : ℤ) ≤ ∑ y, D y)
    (hmax : ∑ y, S y ≤ 3 * (Fintype.card Y : ℤ)) :
    (∑ y, D y) = 2 * (Fintype.card Y : ℤ) ∧
    ∀ y, (S y = 2 ∧ D y = 0) ∨ (S y = 4 ∧ D y = 4) := by
  classical
  let E := fun y => 2 * S y - 4 - D y
  have he (y : Y) : 0 ≤ E y := by
    dsimp [E]
    rcases hgap y with h | h <;> linarith [hs y, hd y]
  have hid : (∑ y, E y) = 2 * (∑ y, S y) -
      4 * (Fintype.card Y : ℤ) - ∑ y, D y := by
    simp [E, Finset.sum_sub_distrib, ← Finset.mul_sum] <;> ring
  have hz : (∑ y, E y) = 0 :=
    le_antisymm (by linarith only [hid, hmin, hmax]) (Finset.sum_nonneg fun y _ => he y)
  constructor
  · linarith only [hid, hz, hmin, hmax]
  · intro y
    have hy := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => he z)).mp hz y (Finset.mem_univ y)
    change 2 * S y - 4 - D y = 0 at hy
    rcases hgap y with h | h
    · left; omega
    · right
      have := hd y
      omega

-- On an independent set in the monomial co-occurrence graph the
-- polynomial is affine after conditioning. m is the number of live
-- affine coefficients in a slice, w the conditional nonzero density.
-- For large m one-target Littlewood-Offord supplies hlarge.
theorem scIndependentObstruction {Y : Type*} [Fintype Y]
    (m w : Y → ℝ) (r δ H : ℝ) (hr : 0 < r) (hδ : 0 < δ)
    (hδ' : δ ≤ 1) (hH : 0 < H)
    (hm : ∀ y, 0 ≤ m y ∧ m y ≤ r) (hw : ∀ y, 0 ≤ w y)
    (hlive : ∀ y, 0 < m y → 1/2 ≤ w y)
    (hlarge : ∀ y, r/2 < m y → 1-δ/4 ≤ w y)
    (hder : r*H ≤ ∑ y, m y)
    (hsparse : ∑ y, w y ≤ (1-δ/2)*H) : False := by
  have hc : 0 ≤ 1-δ/4 := by linarith
  have hp (y : Y) : (1-δ/4)*m y ≤ r*w y := by
    by_cases hz : 0 < m y
    · by_cases hb : r/2 < m y
      · exact le_trans (mul_le_mul_of_nonneg_left (hm y).2 hc)
          (by simpa only [mul_comm r (w y)] using
            mul_le_mul_of_nonneg_right (hlarge y hb) hr.le)
      · have h₁ := mul_le_mul_of_nonneg_right (show 1-δ/4 ≤ 1 by linarith) (hm y).1
        have h₂ := mul_le_mul_of_nonneg_left (hlive y hz) hr.le
        linarith only [h₁, h₂, hb]
    · have hzero : m y = 0 := le_antisymm (le_of_not_gt hz) (hm y).1
      simpa only [hzero, mul_zero] using mul_nonneg hr.le (hw y)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun y _ => hp y)
  simp only [← Finset.mul_sum] at hsum
  have h₁ := mul_le_mul_of_nonneg_left hder hc
  have h₂ := mul_le_mul_of_nonneg_left hsparse hr.le
  nlinarith only [hsum, h₁, h₂, mul_pos (mul_pos hr hδ) hH]
```
