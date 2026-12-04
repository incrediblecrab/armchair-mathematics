```lean
namespace CyclicSmooth

variable {G E : Type*} [Fintype G] [AddCommGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def avg (p : G → ℝ) (F : G → E) (x : G) : E :=
  ∑ y, p y • F (x+y)

theorem shift_sum {V : Type*} [AddCommMonoid V] (f : G → V) (h : G) :
    (∑ y, f (y+h)) = ∑ y, f y := by
  let e : G ≃ G := ⟨fun y => y+h, fun y => y-h, fun y => by simp, fun y => by simp⟩
  exact e.sum_comp f

theorem avg_difference (p : G → ℝ) (F : G → E) (x h : G) :
    avg p F (x+h) - avg p F x =
      ∑ y, (p (y-h) - p y) • (F (x+y) - F x) := by
  have reindex : avg p F (x+h) = ∑ y, p (y-h) • F (x+y) := by
    calc
      _ = ∑ y, p ((y+h)-h) • F (x+(y+h)) := by
        simp [avg, add_assoc, add_comm, add_left_comm]
      _ = _ := shift_sum (fun y => p (y-h) • F (x+y)) h
  have mass : (∑ y, (p (y-h) - p y)) = 0 := by
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    simpa only [sub_eq_add_neg] using shift_sum p (-h)
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, ← Finset.sum_smul, mass, zero_smul, sub_zero, reindex]
  unfold avg
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun y _ => (sub_smul ..).symm

theorem avg_delta_bound (p : G → ℝ) (F : G → E) (x h : G) (M : ℝ)
    (localBound : ∀ y, p (y-h) ≠ p y → ‖F (x+y) - F x‖ ≤ M) :
    ‖avg p F (x+h) - avg p F x‖ ≤ (∑ y, |p (y-h) - p y|) * M := by
  rw [avg_difference, Finset.sum_mul]
  apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum
  intro y _
  rw [norm_smul, Real.norm_eq_abs]
  by_cases he : p (y-h) = p y
  · simp [he]
  · exact mul_le_mul_of_nonneg_left (localBound y he) (abs_nonneg _)

theorem avg_near (p : G → ℝ) (F : G → E) (x : G) (M : ℝ)
    (hp : ∀ y, 0 ≤ p y) (mass : ∑ y, p y = 1)
    (guard : ∀ y, p y ≠ 0 → ‖F (x+y) - F x‖ ≤ M) :
    ‖avg p F x - F x‖ ≤ M := by
  have id' : avg p F x - F x = ∑ y, p y • (F (x+y) - F x) := by
    simp only [avg, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, mass, one_smul]
  rw [id']
  calc
    _ ≤ ∑ y, ‖p y • (F (x+y) - F x)‖ := norm_sum_le ..
    _ ≤ ∑ y, p y * M := by
      apply Finset.sum_le_sum
      intro y _
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp y)]
      by_cases hy : p y = 0
      · simp [hy]
      · exact mul_le_mul_of_nonneg_left (guard y hy) (hp y)
    _ = M := by rw [← Finset.sum_mul, mass, one_mul]

theorem avg_character (p : G → ℝ) (χ : G → ℂ)
    (hχ : ∀ x y, χ (x+y) = χ x * χ y) (x : G) :
    avg p χ x = χ x * avg p χ 0 := by
  simp only [avg, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [hχ, mul_smul_comm]

end CyclicSmooth
```
