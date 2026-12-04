```lean
theorem fiberMesh_barycentric_contraction
    (M : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ)
    (hM : ∀ i j, 0 ≤ M i j) (hcol : ∀ j, ∑ i, M i j = 1) :
    (∑ i, |∑ j, M i j * x j|) ≤ ∑ j, |x j| := by
  calc
    _ ≤ ∑ i, ∑ j, M i j * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ ≤ ∑ j, |M i j * x j| := by
          simpa only [Real.norm_eq_abs] using
            (norm_sum_le Finset.univ (fun j => M i j * x j))
        _ = _ := by
          apply Finset.sum_congr rfl
          intro j _
          rw [abs_mul, abs_of_nonneg (hM i j)]
    _ = ∑ j, ∑ i, M i j * |x j| := Finset.sum_comm
    _ = _ := by simp_rw [← Finset.sum_mul, hcol, one_mul]

-- For each lower strip, taking its two full opposite-edge endpoints and
-- one interface knot on each bounding fiber row gives an inscribed
-- tetrahedron of relative volume w(l) * H(i,j₀(l)) * H(i',j₁(l)).
-- The two row indices may be chosen independently, and likewise upstairs.
theorem fiberMesh_warped_strip_obstruction
    {I J L U : Type*} [Fintype I] [Fintype J] [Fintype L] [Fintype U]
    [Nonempty I] [Nonempty J]
    (H : I → J → ℝ) (hH : ∀ i j, 0 ≤ H i j ∧ H i j ≤ 1)
    (j₀ j₁ : L → J) (i₀ i₁ : U → I)
    (w lower : L → ℝ) (v upper : U → ℝ)
    (hw : ∀ l, 0 ≤ w l) (hv : ∀ u, 0 ≤ v u)
    (hw₁ : ∑ l, w l = 1) (hv₁ : ∑ u, v u = 1)
    (hL : ∀ l i i', w l * (H i (j₀ l) * H i' (j₁ l)) ≤ lower l)
    (hU : ∀ u j j', v u * ((1 - H (i₀ u) j) * (1 - H (i₁ u) j')) ≤ upper u) :
    (1 : ℝ) / 2 ≤ (∑ l, lower l) + ∑ u, upper u := by
  classical
  have hex (i : I) := Finset.exists_min_image
    (Finset.univ : Finset J) (H i) Finset.univ_nonempty
  choose j _ hj using hex
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image
    (Finset.univ : Finset I) (fun k => H k (j k)) Finset.univ_nonempty
  let t := H i (j i)
  have ht : 0 ≤ t := (hH i (j i)).1
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr (hH i (j i)).2
  have hrow (q : J) : t ≤ H i q := hj i q (Finset.mem_univ _)
  have hcol (k : I) : 1 - t ≤ 1 - H k (j k) :=
    sub_le_sub_left (hi k (Finset.mem_univ _)) 1
  have hlo (l : L) : w l * (t * t) ≤ lower l :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (hrow (j₀ l)) (hrow (j₁ l)) ht (hH i (j₀ l)).1) (hw l)).trans
      (hL l i i)
  have hup (u : U) : v u * ((1 - t) * (1 - t)) ≤ upper u :=
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (hcol (i₀ u)) (hcol (i₁ u)) ht'
        (sub_nonneg.mpr (hH (i₀ u) (j (i₀ u))).2)) (hv u)).trans
      (hU u (j (i₀ u)) (j (i₁ u)))
  have h₁ := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hlo l)
  have h₂ := Finset.sum_le_sum (s := Finset.univ) (fun u _ => hup u)
  rw [← Finset.sum_mul, hw₁, one_mul] at h₁
  rw [← Finset.sum_mul, hv₁, one_mul] at h₂
  nlinarith only [h₁, h₂, sq_nonneg (t - 1 / 2)]
```
