```lean
namespace RectangleOverlay

open Classical
open scoped BigOperators

private theorem sum_over_fibers {E V R : Type*} [Fintype E] [Fintype V] [Semiring R]
    (p : E → V) (b : ℕ)
    (hb : ∀ x, (Finset.univ.filter (fun e => p e = x)).card = b) (f : V → R) :
    (∑ e : E, f (p e)) = (b : R) * ∑ x : V, f x := by
  classical
  calc
    _ = ∑ e : E, ∑ x : V, if p e = x then f x else 0 := by simp
    _ = ∑ x : V, ∑ e : E, if p e = x then f x else 0 := Finset.sum_comm
    _ = ∑ x : V, (b : R) * f x := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter, Finset.sum_const, hb, nsmul_eq_mul]
    _ = _ := by rw [Finset.mul_sum]

noncomputable def commonCount {V : Type*} [Fintype V] (H : SimpleGraph V)
    (x y : V) : ℕ :=
  ∑ z : V, if H.Adj x z ∧ H.Adj y z then 1 else 0

noncomputable def fourWalks {V : Type*} [Fintype V] (H : SimpleGraph V) : ℝ :=
  ∑ t : V × V, (commonCount H t.1 t.2 : ℝ)^2

variable {E V : Type*} [Fintype E] [Fintype V]
variable (p : E → V) (b : ℕ)
variable (hb : ∀ x, (Finset.univ.filter (fun e => p e = x)).card = b)
variable (H : SimpleGraph V) (K : SimpleGraph E)
variable (hk : ∀ e f, K.Adj e f ↔ H.Adj (p e) (p f))

include hb hk

theorem commonCount_lift (x y : E) :
    commonCount K x y = b * commonCount H (p x) (p y) := by
  classical
  simpa only [commonCount, hk] using
    sum_over_fibers p b hb
      (fun z => if H.Adj (p x) z ∧ H.Adj (p y) z then (1 : ℕ) else 0)

theorem fourWalks_lift : fourWalks K = (b : ℝ)^4 * fourWalks H := by
  classical
  let f : V → V → ℝ := fun x y => (commonCount H x y : ℝ)^2
  have hinner (x : V) :
      (∑ e : E, f x (p e)) = (b : ℝ) * ∑ y : V, f x y :=
    sum_over_fibers p b hb (f x)
  have houter := sum_over_fibers p b hb (fun x => ∑ y : V, f x y)
  simp only [fourWalks, Fintype.sum_prod_type]
  calc
    _ = ∑ e : E, ∑ g : E, (b : ℝ)^2 * f (p e) (p g) := by
      simp only [f, commonCount_lift p b hb H K hk, Nat.cast_mul, mul_pow]
    _ = (b : ℝ)^2 * ((b : ℝ) * ((b : ℝ) * ∑ x : V, ∑ y : V, f x y)) := by
      simp_rw [← Finset.mul_sum, hinner, ← Finset.mul_sum, houter]
    _ = _ := by dsimp only [f]; ring

theorem mixed_wedges_sq_le (S : Finset (E × E)) :
    (∑ t ∈ S, (commonCount K t.1 t.2 : ℝ))^2 ≤
      (S.card : ℝ) * ((b : ℝ)^4 * fourWalks H) := by
  classical
  let f : E × E → ℝ := fun t => commonCount K t.1 t.2
  calc
    _ ≤ (S.card : ℝ) * ∑ t ∈ S, (f t)^2 := by
      simpa [f] using Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) f
    _ ≤ (S.card : ℝ) * fourWalks K := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
        (fun _ _ _ => sq_nonneg _)
    _ = _ := by rw [fourWalks_lift p b hb H K hk]

end RectangleOverlay
```
