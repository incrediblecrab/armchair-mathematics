```lean
namespace GramModThree

/-- Twice the cosine score, represented without rounding. -/
def phase2 (k : ℕ) : ℤ := if k % 3 = 1 then 2 else -1

theorem bin_bound (k : ℕ) :
    4 + 4 * phase2 k ≤ 3 * (k : ℤ) + 9 * (if k = 1 then (1 : ℤ) else 0) := by
  unfold phase2
  split_ifs <;> omega

theorem mesh_bound {M : ℕ} (K : Fin M → ℕ) :
    4 * (M : ℤ) + 4 * (∑ j, phase2 (K j)) ≤
      3 * (∑ j, (K j : ℤ)) + 9 * (∑ j, if K j = 1 then (1 : ℤ) else 0) := by
  simpa only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (M : ℤ) 4] using
    (Finset.sum_le_sum (s := Finset.univ) (fun (j : Fin M) _ => bin_bound (K j)))

end GramModThree
```
