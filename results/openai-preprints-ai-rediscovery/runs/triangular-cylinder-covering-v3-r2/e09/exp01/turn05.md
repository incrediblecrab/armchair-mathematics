```lean
namespace BipyramidOverlap

abbrev Slopes := Fin 3 → ℝ

noncomputable def posSum (a : Slopes) : ℝ := ∑ i, max (a i) 0

-- In oblique coordinates the i-th barycentric coordinate at height t
-- is bounded below by both t*aᵢ and t*bᵢ. Intersect two such slices.
noncomputable def joint (a b : Slopes) (t s : ℝ) (i : Fin 3) : ℝ :=
  max (max (t*a i) (t*b i)) (max ((t+s)*a i) ((t+s)*b i))

theorem sum_two_planes (a J : Slopes) (t s : ℝ) (hs : 0 ≤ s)
    (h₀ : ∀ i, t*a i ≤ J i) (h₁ : ∀ i, (t+s)*a i ≤ J i) :
    t*(∑ i, a i) + s*posSum a ≤ ∑ i, J i := by
  unfold posSum
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rcases le_total (a i) 0 with h | h
  · simpa [max_eq_right h] using h₀ i
  · rw [max_eq_left h, ← add_mul]
    exact h₁ i

noncomputable def tent (h k c R t : ℝ) : ℝ :=
  max (min (R - (t-c)/h) (R + (t-c)/k)) 0

-- The overlap profile is bounded by a translated tent, even when the
-- actual residual footprint is a nonconvex union of swept polygons.
theorem joint_scale_le_tent (a b : Slopes) (h k t s : ℝ)
    (hh : 0 < h) (hk : 0 < k) (hhk : h+k=1) (hs : 0 ≤ s)
    (ha : ∑ i, a i = 1/h) (hb : ∑ i, b i = -1/k) :
    let F := h*posSum a + k*posSum b
    let c := h*k*s*(posSum b - posSum a)
    max (1 - ∑ i, joint a b t s i) 0 ≤ tent h k c (1-s*F) t := by
  dsimp only
  have H := sum_two_planes a (joint a b t s) t s hs
    (fun i => (le_max_left _ _).trans (le_max_left _ _))
    (fun i => (le_max_left _ _).trans (le_max_right _ _))
  have K := sum_two_planes b (joint a b t s) t s hs
    (fun i => (le_max_right _ _).trans (le_max_left _ _))
    (fun i => (le_max_right _ _).trans (le_max_right _ _))
  rw [ha] at H
  rw [hb] at K
  unfold tent
  apply max_le_max_right
  apply le_min
  · have eq : 1 - s*(h*posSum a + k*posSum b) -
        (t-h*k*s*(posSum b-posSum a))/h =
        1 - (t*(1/h) + s*posSum a) := by
      field_simp [hh.ne']
      linear_combination -(h*s*posSum a)*hhk
    linarith only [H, eq]
  · have eq : 1 - s*(h*posSum a + k*posSum b) +
        (t-h*k*s*(posSum b-posSum a))/k =
        1 - (t*(-1/k) + s*posSum b) := by
      field_simp [hk.ne']
      linear_combination -(k*s*posSum b)*hhk
    linarith only [K, eq]

end BipyramidOverlap
```
