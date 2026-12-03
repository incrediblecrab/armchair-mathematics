```lean
namespace CanonicalForcing

variable {V : Type} [Fintype V]

def gap (M : V → V → ℚ) (z : V → ℚ) (i : V) : ℚ := ∑ j, M i j * z j
def res (M : V → V → ℚ) (y : V → ℚ) (j : V) : ℚ := ∑ i, y i * M i j

variable [DecidableEq V]

-- The gaps here are in the full matrix, not just in G-d. Thus losses
-- in the first deletion do not need to be added back in the second.
structure Certificate (M : V → V → ℚ) (d v : V) (m : ℚ) (z : V → ℚ) : Prop where
  positive : 0 < m
  nonnegative : ∀ j, 0 ≤ z j
  deleted : z d = 0
  identity : ∀ i, gap M z i = m - (if i = v then 1 else 0)

private theorem pairing {M : V → V → ℚ} {d v : V} {m : ℚ} {z : V → ℚ}
    (h : Certificate M d v m z) (y : V → ℚ) :
    m * (∑ i, y i) - y v = ∑ j, res M y j * z j := by
  calc
    _ = ∑ i, y i * gap M z i := by
      simp only [h.identity, mul_sub, mul_ite, mul_one, mul_zero,
        Finset.sum_sub_distrib, ← Finset.sum_mul]
      simp [mul_comm]
    _ = ∑ j, res M y j * z j := by
      simp only [gap, res, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

theorem single_share {M : V → V → ℚ} {d v : V} {m : ℚ} {z : V → ℚ}
    (h : Certificate M d v m z) (y : V → ℚ)
    (hoff : ∀ j, j ≠ d → res M y j ≤ 0) :
    m * (∑ i, y i) ≤ y v := by
  apply sub_nonpos.mp
  rw [pairing h y]
  apply Finset.sum_nonpos
  intro j _
  by_cases hj : j = d
  · simp [hj, h.deleted]
  · exact mul_nonpos_of_nonpos_of_nonneg (hoff j hj) (h.nonnegative j)

theorem double_budget {M : V → V → ℚ} {d v : V} {m : ℚ} {z : V → ℚ}
    (h : Certificate M d v m z) (y : V → ℚ)
    (hoff : ∀ j, j ≠ d → j ≠ v → res M y j ≤ 0) :
    m * (∑ i, y i) - y v ≤ res M y v * z v := by
  rw [pairing h y]
  calc
    _ ≤ ∑ j : V, if j = v then res M y v * z v else 0 := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hj : j = v
      · simp [hj]
      rw [if_neg hj]
      by_cases hd : j = d
      · simp [hd, h.deleted]
      · exact mul_nonpos_of_nonpos_of_nonneg (hoff j hd hj) (h.nonnegative j)
    _ = _ := by simp

theorem common_positive {M : V → V → ℚ} {d v : V} {m : ℚ} {z : V → ℚ}
    (h : Certificate M d v m z) (y : V → ℚ) (hy : 0 < ∑ i, y i)
    (hyv : y v = 0) (hoff : ∀ j, j ≠ d → j ≠ v → res M y j ≤ 0) :
    0 < res M y v ∧ 0 < z v := by
  have hh := double_budget h y hoff
  rw [hyv, sub_zero] at hh
  have hp := (mul_pos h.positive hy).trans_le hh
  rcases (mul_pos_iff.mp hp) with H | H
  · exact H
  · exact ((h.nonnegative v).not_gt H.2).elim

-- In a minimum obstruction B is the nonnegative inverse and x = B 1.
-- The local assumption needs only a dual off column v, zero at v.
theorem exists_certificate (M B : V → V → ℚ) (x : V → ℚ)
    (hB : ∀ i j, 0 ≤ B i j)
    (inv : ∀ i j, (∑ k, M i k * B k j) = if i = j then 1 else 0)
    (hx : ∀ i, 0 < x i) (balance : ∀ i, gap M x i = 1)
    (v : V) (y : V → ℚ) (hy : 0 < ∑ i, y i) (hyv : y v = 0)
    (hoff : ∀ j, j ≠ v → res M y j ≤ 0) :
    ∃ (d : V) (m : ℚ) (z : V → ℚ), d ≠ v ∧
      m = B d v / x d ∧ (∀ j, z j = m * x j - B j v) ∧ Certificate M d v m z := by
  classical
  have hpos : ∃ i, 0 < B i v := by
    by_contra! h
    have hz : ∀ i, B i v = 0 := fun i => le_antisymm (h i) (hB i v)
    have hh := inv v v
    simp [hz] at hh
  obtain ⟨i, hi⟩ := hpos
  obtain ⟨d, _, hd⟩ := Finset.exists_max_image Finset.univ
    (fun j => B j v / x j) ⟨v, Finset.mem_univ _⟩
  let m := B d v / x d
  let z (j : V) := m * x j - B j v
  have hm : 0 < m := (div_pos hi (hx i)).trans_le (hd i (Finset.mem_univ _))
  have hc : Certificate M d v m z := by
    refine ⟨hm, fun j => sub_nonneg.mpr ((div_le_iff₀ (hx j)).mp
      (hd j (Finset.mem_univ _))), ?_, ?_⟩
    · simp [z, m, (hx d).ne']
    · intro a
      calc
        gap M z a = m * gap M x a - ∑ k, M a k * B k v := by
          simp only [gap, z, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl fun k _ => by ring
        _ = _ := by rw [balance, mul_one, inv]
  refine ⟨d, m, z, ?_, rfl, fun _ => rfl, hc⟩
  rintro rfl
  have h := single_share hc y hoff
  rw [hyv] at h
  exact (not_lt_of_ge h) (mul_pos hm hy)

theorem mutual_maxima_common {M : V → V → ℚ} {d v : V} {m n : ℚ} {z w : V → ℚ}
    (h₁ : Certificate M d v m z) (h₂ : Certificate M v d n w)
    (y : V → ℚ) (hy : 0 < ∑ i, y i) (hyd : y d = 0) (hyv : y v = 0)
    (hoff : ∀ j, j ≠ d → j ≠ v → res M y j ≤ 0) :
    0 < res M y d ∧ 0 < res M y v :=
  ⟨(common_positive h₂ y hy hyd (fun j hv hd => hoff j hd hv)).1,
   (common_positive h₁ y hy hyv hoff).1⟩

end CanonicalForcing
```
