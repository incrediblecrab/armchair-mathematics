```lean
namespace LevelCharging

noncomputable section

def edge (u a b : ℝ) : ℕ :=
  if (a < u ∧ u < b) ∨ (b < u ∧ u < a) then 1 else 0

def mark (y a : ℝ) : ℕ :=
  if 0 ≤ a ∧ a ≤ y then 1 else 0

theorem edge_charge {y : ℝ} (hy : 0 < y) (a b : ℝ) :
    edge y a b ≤ edge 0 a b + mark y a + mark y b := by
  have rising {p q : ℝ} (hp : p < y) (hq : y < q) :
      1 ≤ edge 0 p q + mark y p := by
    by_cases hn : p < 0
    · have hc : (p < 0 ∧ 0 < q) ∨ (q < 0 ∧ 0 < p) := Or.inl ⟨hn, hy.trans hq⟩
      rw [show edge 0 p q = 1 from if_pos hc]
      omega
    · have hm : 0 ≤ p ∧ p ≤ y := ⟨le_of_not_gt hn, hp.le⟩
      rw [show mark y p = 1 from if_pos hm]
      omega
  by_cases hc : (a < y ∧ y < b) ∨ (b < y ∧ y < a)
  · rw [show edge y a b = 1 from if_pos hc]
    rcases hc with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · have h := rising ha hb
      omega
    · have h := rising hb ha
      have he : edge 0 b a = edge 0 a b := by
        unfold edge
        rw [or_comm (b < 0 ∧ 0 < a)]
      rw [he] at h
      omega
  · rw [show edge y a b = 0 from if_neg hc]
    exact Nat.zero_le _

def crossings (a : ℕ → ℝ) (u : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, edge u (a i) (a (i + 1))

def interiorMarks (a : ℕ → ℝ) (y : ℝ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, mark y (a (i + 1))

private theorem crossings_succ (a : ℕ → ℝ) (u : ℝ) (n : ℕ) :
    crossings a u (n + 1) = crossings a u n + edge u (a n) (a (n + 1)) := by
  simp only [crossings, Finset.sum_range_succ]

private theorem interiorMarks_succ (a : ℕ → ℝ) (y : ℝ) (n : ℕ) :
    interiorMarks a y (n + 1) = interiorMarks a y n + mark y (a (n + 1)) := by
  simp only [interiorMarks, Finset.sum_range_succ]

theorem charging_with_endpoints (a : ℕ → ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    crossings a y (n + 1) ≤ crossings a 0 (n + 1) + 2 * interiorMarks a y n +
      mark y (a 0) + mark y (a (n + 1)) := by
  induction n with
  | zero =>
    simpa [crossings, interiorMarks] using edge_charge hy (a 0) (a 1)
  | succ n ih =>
    rw [crossings_succ a y (n + 1), crossings_succ a 0 (n + 1), interiorMarks_succ]
    have h := edge_charge hy (a (n + 1)) (a (n + 2))
    omega

theorem finite_charging (a : ℕ → ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    crossings a y (n + 1) ≤ crossings a 0 (n + 1) + 2 * interiorMarks a y n + 2 := by
  have hm (x : ℝ) : mark y x ≤ 1 := by
    unfold mark
    split <;> decide
  have h := charging_with_endpoints a hy n
  have hL := hm (a 0)
  have hR := hm (a (n + 1))
  omega

end
end LevelCharging
```
