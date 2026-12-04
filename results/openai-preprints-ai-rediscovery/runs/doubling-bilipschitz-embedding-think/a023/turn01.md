```lean
theorem directional_detour_of_dimension_obstruction
    {X : Type*} [PseudoMetricSpace X] {k : ℕ} {a c t L : ℝ}
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hbudget : c^2 + t^2 ≤ a^2)
    (hbad : ¬ ∃ g : X → EuclideanSpace ℝ (Fin k), ∀ x y : X,
      c * dist x y ≤ dist (g x) (g y) ∧ dist (g x) (g y) ≤ L * dist x y)
    (f : X → EuclideanSpace ℝ (Fin (k+1)))
    (hf : ∀ x y : X, a * dist x y ≤ dist (f x) (f y) ∧
      dist (f x) (f y) ≤ L * dist x y)
    (v : EuclideanSpace ℝ (Fin (k+1))) (hv : ‖v‖ = 1) :
    ∃ x y : X, x ≠ y ∧ ∀ p q : EuclideanSpace ℝ (Fin (k+1)),
      inner ℝ v (q - p) + t * dist x y < dist (f x) p + dist q (f y) := by
  classical
  let E := EuclideanSpace ℝ (Fin (k+1))
  let j : E →ₗ[ℝ] ℝ := (innerSL ℝ v).toLinearMap
  have hjv : j v = 1 := by
    change inner ℝ v v = 1
    simp only [real_inner_self_eq_norm_sq, hv, one_pow]
  have hrange : j.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro z
    exact ⟨z • v, by simp only [map_smul, hjv, smul_eq_mul, mul_one]⟩
  have hrank : Module.finrank ℝ j.ker = k := by
    have H : 1 + Module.finrank ℝ j.ker = k + 1 := by
      simpa [hrange, E] using j.finrank_range_add_finrank_ker
    omega
  let g (x : X) : j.ker :=
    ⟨f x - j (f x) • v, by
      change j (f x - j (f x) • v) = 0
      simp only [map_sub, map_smul, hjv, smul_eq_mul, mul_one, sub_self]⟩
  have hsub (x y : X) : (g x : E) - (g y : E) =
      (f x - f y) - (j (f x) - j (f y)) • v := by
    dsimp only [g]
    rw [sub_smul]
    abel
  have energy (x y : X) :
      dist (g x) (g y)^2 + (j (f x) - j (f y))^2 = dist (f x) (f y)^2 := by
    change dist (g x : E) (g y : E)^2 + _ = _
    have hi : inner ℝ (f x - f y) v = j (f x) - j (f y) := by
      rw [← map_sub]
      change inner ℝ (f x - f y) v = inner ℝ v (f x - f y)
      apply real_inner_comm
    simp only [dist_eq_norm, hsub]
    rw [norm_sub_sq_real (f x - f y) ((j (f x) - j (f y)) • v),
      norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs, real_inner_smul_right, hi]
    ring
  have gap : ∃ x y : X, x ≠ y ∧ t * dist x y < j (f x) - j (f y) := by
    by_contra hn
    have upper (x y : X) : j (f x) - j (f y) ≤ t * dist x y := by
      by_cases he : x = y
      · simp [he]
      · exact le_of_not_gt fun h => hn ⟨x, y, he, h⟩
    have chart : ∃ w : X → EuclideanSpace ℝ (Fin (Module.finrank ℝ j.ker)),
        ∀ x y : X, c * dist x y ≤ dist (w x) (w y) ∧
          dist (w x) (w y) ≤ L * dist x y := by
      let B := (stdOrthonormalBasis ℝ j.ker).repr
      refine ⟨fun x => B (g x), fun x y => ?_⟩
      simp only [B.dist_map]
      have rev := upper y x
      rw [dist_comm y x] at rev
      have habs : |j (f x) - j (f y)| ≤ t * dist x y :=
        abs_le.mpr ⟨by linarith only [rev], upper x y⟩
      have small := pow_le_pow_left₀ (abs_nonneg _) habs 2
      rw [sq_abs] at small
      have large := pow_le_pow_left₀ (mul_nonneg ha dist_nonneg) (hf x y).1 2
      have budget := mul_le_mul_of_nonneg_right hbudget (sq_nonneg (dist x y))
      constructor
      · apply (sq_le_sq₀ (mul_nonneg hc dist_nonneg) dist_nonneg).mp
        nlinarith only [energy x y, small, large, budget]
      · apply le_trans _ (hf x y).2
        apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
        linarith only [energy x y, sq_nonneg (j (f x) - j (f y))]
    exact hbad (by simpa only [hrank] using chart)
  obtain ⟨x, y, hxy, hgap⟩ := gap
  refine ⟨x, y, hxy, fun p q => ?_⟩
  have lip (w z : E) : j w - j z ≤ dist w z := by
    rw [← map_sub, dist_eq_norm]
    change inner ℝ v (w - z) ≤ ‖w - z‖
    simpa only [hv, one_mul] using real_inner_le_norm v (w - z)
  change j (q - p) + _ < _
  rw [map_sub]
  linarith only [hgap, lip (f x) p, lip q (f y)]
```
