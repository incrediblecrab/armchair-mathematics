```lean
open scoped BigOperators ComplexConjugate

theorem shiftGram_border_update {ι κ : Type*} [Fintype ι]
    (G : ι → ι → ℂ) (g p : ι → ℂ) (γ : ℂ)
    (y x : ι → κ → ℂ) (t : κ → ℂ)
    (hG : ∀ i j, conj (G i j) = G j i)
    (hx : ∀ i a, (∑ j, G i j * x j a) = y i a)
    (hp : ∀ i, (∑ j, G i j * p j) = g i)
    (d : ℝ) (hd : 0 < d)
    (hpivot : γ - (∑ j, conj (g j) * p j) = (d : ℂ)) :
    let r := fun a => t a - ∑ j, conj (g j) * x j a
    ∃ (x' : ι → κ → ℂ) (c : κ → ℂ),
      (∀ i a, (∑ j, G i j * x' j a) + g i * c a = y i a) ∧
      (∀ a, (∑ j, conj (g j) * x' j a) + γ * c a = t a) ∧
      (∀ a b, (∑ i, conj (y i a) * x' i b) + conj (t a) * c b =
        (∑ i, conj (y i a) * x i b) + conj (r a) * r b / (d : ℂ)) := by
  classical
  let r (a : κ) := t a - ∑ j, conj (g j) * x j a
  let c (a : κ) := r a / (d : ℂ)
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hc (a : κ) : (d : ℂ) * c a = r a := by
    dsimp only [c]
    field_simp
  have cross (a : κ) :
      (∑ i, conj (y i a) * p i) = conj (∑ j, conj (g j) * x j a) := calc
    _ = ∑ i, ∑ j, conj (x j a) * (G j i * p i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← hx i a, map_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_mul, hG]
      ring
    _ = ∑ j, conj (x j a) * g j := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hp]
    _ = _ := by
      simp only [map_sum, map_mul, Complex.conj_conj]
      apply Finset.sum_congr rfl
      intro j _
      ring
  refine ⟨fun i a => x i a - p i * c a, c, ?_, ?_, ?_⟩
  · intro i a
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, hx, hp]
    ring
  · intro a
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul]
    calc
      _ = (∑ j, conj (g j) * x j a) + (γ - ∑ j, conj (g j) * p j) * c a := by ring
      _ = _ := by rw [hpivot, hc]; dsimp only [r]; ring
  · intro a b
    change (∑ i, conj (y i a) * (x i b - p i * c b)) + conj (t a) * c b =
      (∑ i, conj (y i a) * x i b) + conj (r a) * r b / (d : ℂ)
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, cross]
    dsimp only [c, r]
    rw [map_sub]
    ring
```
