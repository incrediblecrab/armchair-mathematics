```lean
open scoped BigOperators

theorem ternary_normalized_square_rows
    {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (E : Fin 3 → H →L[ℂ] V) (S : H →L[ℂ] H) (X : V →L[ℂ] V)
    (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h₀ : ∀ x, E 0 (S x) = b • X (E 2 x))
    (h₁ : ∀ x, E 1 (S x) = (b * a) • E 0 x)
    (h₂ : ∀ x, E 2 (S x) = (-(b * a)) • E 1 x) :
    let A := (-3 / (b * a)^2) • S^2
    ∀ x, E 0 (A x) = (3 / a) • X (E 1 x) ∧
         E 1 (A x) = (-(3 / a)) • X (E 2 x) ∧
         E 2 (A x) = (3 : ℂ) • E 0 x := by
  dsimp only
  intro x
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [ContinuousLinearMap.smul_apply, pow_two, ContinuousLinearMap.mul_apply,
      map_smul, h₀, h₁, h₂, smul_smul] <;>
    congr 1 <;> field_simp [ha, hb] <;> ring

theorem ternary_flat_cut_moments
    {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (E : H →ₗᵢ[ℂ] PiLp 2 (fun _ : Fin 3 => V))
    (x y z : H) (v w t : V)
    (hx : ∀ i, E x i = v) (hy : ∀ i, E y i = w)
    (hz₀ : E z 0 = t) (hz₁ : E z 1 = -t) (hz₂ : E z 2 = (3 : ℂ) • v) :
    inner ℂ y z = inner ℂ y x ∧ ‖z‖^2 = 3 * ‖x‖^2 + 2 * ‖t‖^2 := by
  have hip (u u' : H) : inner ℂ u u' = ∑ i, inner ℂ (E u i) (E u' i) := by
    rw [← E.inner_map_map u u']
    rfl
  have hnorm (u : H) : ‖u‖^2 = ∑ i, ‖E u i‖^2 := by
    rw [← E.norm_map u]
    exact?
  constructor
  · rw [hip y z, hip y x]
    simp only [Fin.sum_univ_three, hx, hy, hz₀, hz₁, hz₂, inner_neg_right, inner_smul_right]
    ring
  · rw [hnorm z, hnorm x]
    simp only [Fin.sum_univ_three, hx, hz₀, hz₁, hz₂, norm_neg, norm_smul]
    norm_num <;> ring
```
