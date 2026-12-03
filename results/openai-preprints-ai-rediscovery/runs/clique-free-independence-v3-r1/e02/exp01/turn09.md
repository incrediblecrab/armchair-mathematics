```lean
theorem thinning_product_mass {L : Type*} [Fintype L] [DecidableEq L]
    {Ω : L → Type*} [∀ i, Fintype (Ω i)]
    (w f : (i : L) → Ω i → ℝ) :
    (∑ ω : (i : L) → Ω i, (∏ i, w i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ a, w i a * f i a := by
  simp_rw [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i a => w i a * f i a)).symm

theorem thinning_disjoint_product_mass {L : Type*} [Fintype L] [DecidableEq L]
    {Ω : L → Type*} [∀ i, Fintype (Ω i)]
    (w f g : (i : L) → Ω i → ℝ) (hw : ∀ i, ∑ a, w i a = 1)
    (hdis : ∀ i, (∀ a, f i a = 1) ∨ (∀ a, g i a = 1)) :
    (∑ ω : (i : L) → Ω i,
      (∏ i, w i (ω i)) * ((∏ i, f i (ω i)) * ∏ i, g i (ω i))) =
      (∏ i, ∑ a, w i a * f i a) * ∏ i, ∑ a, w i a * g i a := by
  calc
    _ = ∑ ω : (i : L) → Ω i,
        (∏ i, w i (ω i)) * ∏ i, (f i (ω i) * g i (ω i)) := by
      simp only [Finset.prod_mul_distrib]
    _ = ∏ i, ∑ a, w i a * (f i a * g i a) :=
      thinning_product_mass w (fun i a => f i a * g i a)
    _ = _ := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      rcases hdis i with h | h <;> simp [h, hw]

-- Integrate the deterministic repair inequality over independent local
-- masks. E need only contain the edges not repaired by any shared mask.
-- Private coordinates may be included to equalize acceptance probabilities.
theorem thinning_mask_exchange_budget {L U : Type*}
    [Fintype L] [DecidableEq L] {Ω : L → Type*} [∀ i, Fintype (Ω i)]
    (w : (i : L) → Ω i → ℝ) (f : U → (i : L) → Ω i → ℝ)
    (I : Finset U) (E : Finset (U × U)) (s : ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (hnorm : ∀ i, ∑ a, w i a = 1)
    (hdis : ∀ e ∈ E, ∀ i, (∀ a, f e.1 i a = 1) ∨ (∀ a, f e.2 i a = 1)) :
    let W := fun (ω : (i : L) → Ω i) => ∏ i, w i (ω i)
    let X := fun (u : U) (ω : (i : L) → Ω i) => ∏ i, f u i (ω i)
    let p := fun u => ∏ i, ∑ a, w i a * f u i a
    (∀ ω, (∑ u ∈ I, X u ω) ≤ s + ∑ e ∈ E, X e.1 ω * X e.2 ω) →
      (∑ u ∈ I, p u) ≤ s + ∑ e ∈ E, p e.1 * p e.2 := by
  classical
  intro W X p hd
  have hW : ∑ ω, W ω = 1 := by
    simpa [W, hnorm] using thinning_product_mass w (fun _ _ => (1 : ℝ))
  have hm (u : U) : ∑ ω, W ω * X u ω = p u := thinning_product_mass w (f u)
  have he (e : U × U) (he : e ∈ E) :
      ∑ ω, W ω * (X e.1 ω * X e.2 ω) = p e.1 * p e.2 :=
    thinning_disjoint_product_mass w (f e.1) (f e.2) hnorm (hdis e he)
  calc
    _ = ∑ ω, W ω * ∑ u ∈ I, X u ω := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun u _ => (hm u).symm)
    _ ≤ ∑ ω, W ω * (s + ∑ e ∈ E, X e.1 ω * X e.2 ω) := by
      apply Finset.sum_le_sum
      intro ω _
      exact mul_le_mul_of_nonneg_left (hd ω) (Finset.prod_nonneg (fun i _ => hw i (ω i)))
    _ = _ := by
      simp_rw [mul_add, Finset.mul_sum]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, hW, one_mul]
      congr 1
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl he
```
