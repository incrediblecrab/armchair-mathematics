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

theorem cut_discrepancy_lift {E X : Type*} [Fintype E] [Fintype X]
    (p : E → X) (b : ℕ) (hb : ∀ x, fiberLoad p Finset.univ x ≤ b)
    (A : X → X → ℝ) (rho lam : ℝ)
    (hmix : ∀ u v : X → ℝ,
      ((∑ x, u x * ∑ y, A x y * v y) - rho * (∑ x, u x) * ∑ y, v y)^2 ≤
        lam^2 * (∑ x, (u x)^2) * ∑ y, (v y)^2)
    (U V : Finset E) :
    ((∑ e ∈ U, ∑ f ∈ V, A (p e) (p f)) - rho * U.card * V.card)^2 ≤
      ((b : ℝ)*lam)^2 * U.card * V.card := by
  classical
  have hc : (∑ e ∈ U, ∑ f ∈ V, A (p e) (p f)) =
      ∑ x, (fiberLoad p U x : ℝ) * ∑ y, A x y * (fiberLoad p V y : ℝ) := by
    rw [compress_sum p U (fun x => ∑ f ∈ V, A x (p f))]
    apply Finset.sum_congr rfl
    intro x _
    rw [compress_sum p V (A x)]
    exact congrArg ((fiberLoad p U x : ℝ) * ·)
      (Finset.sum_congr rfl (fun y _ => mul_comm _ _))
  rw [hc]
  have h := hmix (fun x => (fiberLoad p U x : ℝ)) (fun y => (fiberLoad p V y : ℝ))
  rw [load_mass, load_mass] at h
  calc
    _ ≤ _ := h
    _ ≤ lam^2 * ((b : ℝ) * U.card) * ((b : ℝ) * V.card) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (load_energy p b hb U) (sq_nonneg _)
      · exact load_energy p b hb V
      · exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      · positivity
    _ = _ := by ring

-- Apply once with U(y)=red neighbors, V(y)=blue neighbors, and once
-- with both sets equal to the blue neighbors. In both applications the
-- closing edge is tested in the same factor A.
theorem equal_size_cut_family {E X Y : Type*} [Fintype E] [Fintype X] [Fintype Y]
    (p : E → X) (b : ℕ) (hb : ∀ x, fiberLoad p Finset.univ x ≤ b)
    (A : X → X → ℝ) (rho lam : ℝ) (hlam : 0 ≤ lam)
    (hmix : ∀ u v : X → ℝ,
      ((∑ x, u x * ∑ y, A x y * v y) - rho * (∑ x, u x) * ∑ y, v y)^2 ≤
        lam^2 * (∑ x, (u x)^2) * ∑ y, (v y)^2)
    (U V : Y → Finset E) (t : ℕ) (hU : ∀ y, (U y).card = t)
    (hV : ∀ y, (V y).card = t) :
    (∑ y : Y, ∑ e ∈ U y, ∑ f ∈ V y, A (p e) (p f)) ≤
      Fintype.card Y * (rho * t^2 + b * lam * t) := by
  classical
  calc
    _ ≤ ∑ _y : Y, (rho * t^2 + b * lam * t) := by
      apply Finset.sum_le_sum
      intro y _
      have h := cut_discrepancy_lift p b hb A rho lam hmix (U y) (V y)
      rw [hU, hV] at h
      have hh : ((∑ e ∈ U y, ∑ f ∈ V y, A (p e) (p f)) - rho * t * t)^2 ≤
          ((b : ℝ) * lam * t)^2 := h.trans_eq (by ring)
      have hn : 0 ≤ (b : ℝ) * lam * t := by positivity
      have hu := (abs_le.mp (by simpa only [← sq_abs (_ - _)] using
        (show |(∑ e ∈ U y, ∑ f ∈ V y, A (p e) (p f)) - rho * t * t| ≤
          (b : ℝ) * lam * t from
            (sq_le_sq₀ (abs_nonneg _) hn).mp (by rwa [sq_abs])))).2
      linarith only [hu]
    _ = _ := by simp

end RectangleOverlay
```
