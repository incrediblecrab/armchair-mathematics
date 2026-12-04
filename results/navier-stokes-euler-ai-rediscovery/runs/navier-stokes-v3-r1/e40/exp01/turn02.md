```lean
open scoped BigOperators

private def galForm {I J : Type*} [Fintype I] [Fintype J]
    (M : I → J → ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * y j

private theorem galForm_gram {I T : Type*} [Fintype I] [Fintype T]
    (p : T → ℝ) (D : T → I → ℝ) (x : I → ℝ) :
    galForm (fun i j => ∑ k, p k * D k i * D k j) x x =
      ∑ k, p k * (∑ i, D k i * x i)^2 := by
  classical
  unfold galForm
  calc
    _ = ∑ i, ∑ j, ∑ k, p k * (D k i * x i) * (D k j * x j) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ i, ∑ k, ∑ j, p k * (D k i * x i) * (D k j * x j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ k, ∑ i, ∑ j, p k * (D k i * x i) * (D k j * x j) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      calc
        _ = ∑ i, (p k * (D k i * x i)) * (∑ j, D k j * x j) := by
          simp only [Finset.mul_sum]
        _ = (∑ i, p k * (D k i * x i)) * (∑ j, D k j * x j) := by
          rw [Finset.sum_mul]
        _ = _ := by rw [← Finset.mul_sum]; ring

theorem galerkin_low_LDL {I T : Type*} [Fintype I] [DecidableEq I] [Fintype T]
    (M : I → I → ℝ) (a : ℝ) (p : T → ℝ) (D : T → I → ℝ)
    (hp : ∀ k, 0 ≤ p k)
    (cert : ∀ i j, (if i = j then a else 0) - M i j = ∑ k, p k * D k i * D k j)
    (x : I → ℝ) :
    (∑ i, ∑ j, x i * M i j * x j) ≤ a * ∑ i, (x i)^2 := by
  have hn : 0 ≤ galForm (fun i j => (if i = j then a else 0) - M i j) x x := by
    simp_rw [cert]
    rw [galForm_gram]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (sq_nonneg _)
  unfold galForm at hn
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib] at hn
  have hdiag : (∑ i, ∑ j, x i * (if i = j then a else 0) * x j) =
      a * ∑ i, (x i)^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · simp <;> ring
    · intro j _ hji
      simp [Ne.symm hji]
    · simp
  rw [hdiag] at hn
  exact sub_nonneg.mp hn

theorem galerkin_coupling_LDL {I J T : Type*} [Fintype I] [Fintype J]
    [DecidableEq J] [Fintype T]
    (B : I → J → ℝ) (b : ℝ) (p : T → ℝ) (D : T → J → ℝ)
    (hp : ∀ k, 0 ≤ p k)
    (cert : ∀ j l, (if j = l then b^2 else 0) - (∑ i, B i j * B i l) =
      ∑ k, p k * D k j * D k l)
    (x : I → ℝ) (y : J → ℝ) :
    (∑ i, x i * (∑ j, B i j * y j))^2 ≤
      (∑ i, (x i)^2) * (b^2 * ∑ j, (y j)^2) := by
  have h := galerkin_low_LDL (fun j l => ∑ i, B i j * B i l) (b^2) p D hp cert y
  have hg := galForm_gram (fun _ : I => (1 : ℝ)) B y
  simp only [one_mul, galForm] at hg
  rw [hg] at h
  calc
    _ ≤ (∑ i, (x i)^2) * ∑ i, (∑ j, B i j * y j)^2 :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left h (Finset.sum_nonneg fun i _ => sq_nonneg _)
```
