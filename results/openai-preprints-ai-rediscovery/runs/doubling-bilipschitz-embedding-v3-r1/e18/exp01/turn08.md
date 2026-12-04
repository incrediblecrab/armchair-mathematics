```lean
namespace ClusterChart

noncomputable def flattenBlocks {M k : ℕ}
    (u : Fin M → EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin (M*k)) :=
  WithLp.toLp 2 (fun t : Fin (M*k) =>
    u (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)

theorem flattenBlocks_dist {M k : ℕ}
    (u v : Fin M → EuclideanSpace ℝ (Fin k)) :
    (∀ i, dist (u i) (v i) ≤ dist (flattenBlocks u) (flattenBlocks v)) ∧
      dist (flattenBlocks u) (flattenBlocks v) ≤ ∑ i, dist (u i) (v i) := by
  classical
  let e : Fin M × Fin k ≃ Fin (M*k) := finProdFinEquiv
  let w (t : Fin M × Fin k) := dist (u t.1 t.2) (v t.1 t.2) ^ 2
  have sqdist : dist (flattenBlocks u) (flattenBlocks v) ^ 2 =
      ∑ i, dist (u i) (v i) ^ 2 := by
    calc
      _ = ∑ t : Fin (M*k), w (e.symm t) := by
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
        rfl
      _ = ∑ t : Fin M × Fin k, w t := e.symm.sum_comp w
      _ = _ := by
        rw [Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro i _
        rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity)]
  have one_le_total (i : Fin M) : dist (u i) (v i) ≤ ∑ j, dist (u j) (v j) :=
    Finset.single_le_sum (f := fun j => dist (u j) (v j))
      (fun _ _ => dist_nonneg) (Finset.mem_univ i)
  constructor
  · intro i
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [sqdist]
    exact Finset.single_le_sum (f := fun j => dist (u j) (v j) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  · apply (sq_le_sq₀ dist_nonneg (Finset.sum_nonneg (fun _ _ => dist_nonneg))).mp
    rw [sqdist, pow_two (∑ i, dist (u i) (v i)), Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left (one_le_total i) dist_nonneg

theorem admit_of_cluster_blocks {S : Set RealL2} {M k : ℕ}
    (F : S → Fin M → EuclideanSpace ℝ (Fin k)) {c : ℝ}
    (hc : 0 < c) (hc₁ : c ≤ 1)
    (bounds : ∀ x y : S,
      (∑ j, dist (F x j) (F y j)) ≤ (43/28 : ℝ)*dist x y ∧
      ∃ j, c/2*dist x y ≤ dist (F x j) (F y j)) :
    AdmitsBiLipschitzEmbedding S (M*k) := by
  refine ⟨fun x => flattenBlocks (F x), c/2, by positivity, 43/(14*c), ?_, ?_⟩
  · apply (le_div_iff₀ (by positivity : 0 < 14*c)).mpr
    linarith
  · intro x y
    obtain ⟨hs, j, hj⟩ := bounds x y
    obtain ⟨hl, hu⟩ := flattenBlocks_dist (F x) (F y)
    refine ⟨hj.trans (hl j), ?_⟩
    have H : 43/(14*c)*(c/2) = (43/28 : ℝ) := by
      field_simp [hc.ne']
      <;> ring
    rw [H]
    exact hu.trans hs

end ClusterChart
```
