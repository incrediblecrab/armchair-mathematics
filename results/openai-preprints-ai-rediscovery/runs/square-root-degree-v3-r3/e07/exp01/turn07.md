```lean
namespace MixedTree
noncomputable section
open Classical

private theorem kernel {ι : Type*} [Fintype ι] (x y : Cube ι) :
    (∑ u : Finset ι, character u x * character u y) =
      if x = y then (Fintype.card (Cube ι) : ℝ) else 0 := by
  have hp : (Finset.univ : Finset ι).powerset = Finset.univ := by ext; simp
  have e : (∏ i, (sign (x i) * sign (y i) + 1)) =
      ∑ u : Finset ι, character u x * character u y := by
    simp [Finset.prod_add, Finset.prod_mul_distrib, character, hp]
  rw [← e]
  by_cases h : x = y
  · subst y
    have hh (i : ι) : sign (x i) * sign (x i) + 1 = 2 := by
      cases h : x i <;> norm_num [sign, h]
    simp [hh, Cube, Fintype.card_fun]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    cases e₁ : x i <;> cases e₂ : y i <;> simp_all [sign]

theorem inversion {ι : Type*} [Fintype ι] (g : Cube ι → ℝ) (y : Cube ι) :
    (∑ u : Finset ι, fourierCoeff g u * character u y) = g y := by
  have hn : (Fintype.card (Cube ι) : ℝ) ≠ 0 := by positivity
  simp only [fourierCoeff, average, mul_assoc, Finset.sum_mul]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, kernel]
  simp [mul_ite, hn, mul_comm (g y)]

def blockEquiv {ι : Type*} (κ : ι → Type*) :
    Cube (Sigma κ) ≃ ((i : ι) → Cube (κ i)) where
  toFun x i j := x ⟨i,j⟩
  invFun x z := x z.1 z.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem avg_blocks {ι : Type*} [Fintype ι] {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (v : (i : ι) → Cube (κ i) → ℝ) :
    average (fun x : Cube (Sigma κ) => ∏ i, v i (fun j => x ⟨i,j⟩)) =
      ∏ i, average (v i) := by
  let e := blockEquiv κ
  have hcard := Fintype.card_congr e
  have hsum := e.sum_comp (fun y => ∏ i, v i (y i))
  change (Fintype.card (Cube (Sigma κ)) : ℝ)⁻¹ *
    (∑ x : Cube (Sigma κ), ∏ i, v i ((e x) i)) = _
  rw [hsum, hcard, Fintype.card_pi, Nat.cast_prod, ← Fintype.prod_sum]
  simp [average, Finset.prod_mul_distrib]

#check Finset.prod_sigma
#check Finset.prod_sigma'
#check Finset.card_sigma
#check Finset.prod_ite_mem
#check Finset.prod_filter
#check Finset.prod_eq_zero
#check Fintype.prod_sum
#check Fintype.sum_bool

end
end MixedTree
```
