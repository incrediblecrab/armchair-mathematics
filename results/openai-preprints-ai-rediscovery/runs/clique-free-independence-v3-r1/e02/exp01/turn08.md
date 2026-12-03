```lean
-- The local mask at blocker s is chosen independently. The following
-- product-space identity is needed both for single vertices and for
-- pairs of vertices with disjoint blockers.
theorem thinning_product_mass {L : Type*} [Fintype L]
    {Ω : L → Type*} [∀ i, Fintype (Ω i)]
    (w f : (i : L) → Ω i → ℝ) :
    (∑ ω : (i : L) → Ω i, (∏ i, w i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ a, w i a * f i a := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  exact?

-- A random common-neighbor mask covers u with probability deg_s(u)/D.
-- For deg_s(u)<64 use a random color of the low-degree induced graph,
-- properly colored with 64 colors. Mix the two mask choices equally.
-- If u has only two blockers and meets many covered edges, one of its
-- local degrees is large and the other mask supplies the missing factor.
theorem thinning_mask_pair_marginal {D h l p r : ℝ} (hD : 4096 ≤ D)
    (hh : D/4 ≤ h) (hp : h/(2*D) ≤ p)
    (hr₁ : l/(2*D) ≤ r) (hr₂ : l < 64 → 1/128 ≤ r) :
    4/D ≤ p*r := by
  have hd : 0 < D := by linarith
  have hp' : 1/8 ≤ p := by
    have := (div_le_iff₀ (show 0 < 2*D by positivity)).mp hp
    apply le_of_mul_le_mul_right (a := D)
    · linarith
    · exact hd
  have hr' : 32/D ≤ r := by
    apply (div_le_iff₀ hd).mpr
    by_cases h : l < 64
    · have h₁ := mul_le_mul_of_nonneg_right (hr₂ h) hd.le
      linarith
    · have h₁ := (div_le_iff₀ (show 0 < 2*D by positivity)).mp hr₁
      linarith
  have hm := mul_le_mul hp' hr' (by positivity) (by linarith)
  calc
    4/D = (1/8)*(32/D) := by ring
    _ ≤ _ := hm

#check Fintype.prod_sum
#check Finset.prod_univ_sum
#check SimpleGraph.Colorable
#check SimpleGraph.Coloring
#check Finset.exists_notMem_of_card_lt_of_subset
```
