```lean
namespace RectangleOverlay

open Classical
open scoped BigOperators

noncomputable def fiberLoad {E X : Type*} (p : E → X) (U : Finset E) (x : X) : ℕ :=
  (U.filter (fun e => p e = x)).card

private theorem compress_sum {E X : Type*} [Fintype X] (p : E → X)
    (U : Finset E) (f : X → ℝ) :
    (∑ e ∈ U, f (p e)) = ∑ x, (fiberLoad p U x : ℝ) * f x := by
  classical
  calc
    _ = ∑ e ∈ U, ∑ x : X, if p e = x then f x else 0 := by simp
    _ = ∑ x : X, ∑ e ∈ U, if p e = x then f x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, fiberLoad]

private theorem load_mass {E X : Type*} [Fintype X] (p : E → X) (U : Finset E) :
    (∑ x : X, (fiberLoad p U x : ℝ)) = U.card := by
  simpa using (compress_sum p U (fun _ => 1)).symm

private theorem load_energy {E X : Type*} [Fintype E] [Fintype X] (p : E → X)
    (b : ℕ) (hb : ∀ x, fiberLoad p Finset.univ x ≤ b) (U : Finset E) :
    (∑ x : X, (fiberLoad p U x : ℝ)^2) ≤ (b : ℝ) * U.card := by
  classical
  rw [← load_mass p U, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  have h : fiberLoad p U x ≤ b := by
    refine le_trans (Finset.card_le_card ?_) (hb x)
    exact Finset.filter_subset_filter _ (Finset.subset_univ U)
  rw [sq]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

-- A discrepancy bound on just one factor controls both mixed triangle types:
-- the sides U,V can be neighborhoods of either color in the incidence graph.
theorem cut_discrepancy_lift {E X : Type*} [Fintype E] [Fintype X]
    (p : E → X) (b : ℕ) (hb : ∀ x, fiberLoad p Finset.univ x ≤ b)
    (A : X → X → ℝ) (ρ λ₀ : ℝ)
    (hmix : ∀ u v : X → ℝ,
      ((∑ x, u x * ∑ y, A x y * v y) - ρ * (∑ x, u x) * ∑ y, v y)^2 ≤
        λ₀^2 * (∑ x, (u x)^2) * ∑ y, (v y)^2)
    (U V : Finset E) :
    ((∑ e ∈ U, ∑ f ∈ V, A (p e) (p f)) - ρ * U.card * V.card)^2 ≤
      ((b : ℝ)*λ₀)^2 * U.card * V.card := by
  classical
  have hc : (∑ e ∈ U, ∑ f ∈ V, A (p e) (p f)) =
      ∑ x, (fiberLoad p U x : ℝ) * ∑ y, A x y * (fiberLoad p V y : ℝ) := by
    rw [compress_sum p U (fun x => ∑ f ∈ V, A x (p f))]
    apply Finset.sum_congr rfl
    intro x _
    rw [compress_sum p V (A x)]
    simp only [mul_comm (↑(fiberLoad p V _)) _]
  rw [hc]
  have h := hmix (fun x => (fiberLoad p U x : ℝ)) (fun y => (fiberLoad p V y : ℝ))
  rw [load_mass, load_mass] at h
  calc
    _ ≤ _ := h
    _ ≤ λ₀^2 * ((b : ℝ) * U.card) * ((b : ℝ) * V.card) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (load_energy p b hb U) (sq_nonneg _)
      · exact load_energy p b hb V
      · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · positivity
    _ = _ := by ring

end RectangleOverlay
```
