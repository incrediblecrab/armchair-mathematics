```lean
namespace ProductFold

private theorem color_energy {ι E : Type*} [NormedAddCommGroup E]
    (v : ι → E) (A : Finset ι) (M : ℝ) (hM : 0 ≤ M)
    (bound : ∀ i ∈ A, ‖v i‖ ≤ M)
    (sep : ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
      4 * ‖v i‖ ≤ ‖v j‖ ∨ 4 * ‖v j‖ ≤ ‖v i‖) :
    ‖∑ i ∈ A, v i‖ ≤ (4/3 : ℝ) * M ∧
    (∑ i ∈ A, ‖v i‖^2) ≤ (16/15 : ℝ) * M^2 ∧
    (5/12 : ℝ) * (∑ i ∈ A, ‖v i‖^2) ≤ ‖∑ i ∈ A, v i‖^2 ∧
    ‖∑ i ∈ A, v i‖^2 ≤ (5/3 : ℝ) * (∑ i ∈ A, ‖v i‖^2) := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A M with
  | ind n ih =>
    by_cases h0 : A = ∅
    · rw [h0]
      simp only [Finset.sum_empty, norm_zero]
      exact ⟨by positivity, by positivity, by norm_num, by norm_num⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image A (fun j => ‖v j‖)
      (Finset.nonempty_iff_ne_empty.mpr h0)
    let B := A.erase i
    have memB {j} (hj : j ∈ B) : j ≠ i ∧ j ∈ A := Finset.mem_erase.mp hj
    have tail (j) (hj : j ∈ B) : ‖v j‖ ≤ ‖v i‖ / 4 := by
      obtain ⟨hne, hj'⟩ := memB hj
      rcases sep j hj' i hi hne with hh | hh
      · linarith
      · linarith [hmax j hj', norm_nonneg (v j)]
    have cardlt : B.card < n := by
      rw [← hcard]
      exact Finset.card_lt_card (Finset.erase_ssubset hi)
    obtain ⟨hnorm, hsq, _, hup⟩ := ih B.card cardlt B (‖v i‖ / 4)
      (by positivity) tail
      (fun j hj k hk => sep j (memB hj).2 k (memB hk).2) rfl
    let w := ∑ j ∈ B, v j
    let Q := ∑ j ∈ B, ‖v j‖^2
    change ‖w‖ ≤ _ at hnorm
    change Q ≤ _ at hsq
    change ‖w‖^2 ≤ (5/3 : ℝ)*Q at hup
    have he : (∑ j ∈ A, v j) = w + v i := (Finset.sum_erase_add _ _ hi).symm
    have he' : (∑ j ∈ A, ‖v j‖^2) = Q + ‖v i‖^2 := (Finset.sum_erase_add _ _ hi).symm
    rw [he, he']
    have U := norm_add_le w (v i)
    have T : ‖v i‖ ≤ ‖w + v i‖ + ‖w‖ := by
      simpa using norm_sub_le (w + v i) w
    have L := pow_le_pow_left₀ (by positivity : 0 ≤ (2/3 : ℝ)*‖v i‖)
      (show (2/3 : ℝ)*‖v i‖ ≤ ‖w + v i‖ by linarith) 2
    have U2 := pow_le_pow_left₀ (norm_nonneg _) U 2
    have cross := mul_le_mul_of_nonneg_right
      (show ‖w‖ ≤ ‖v i‖/3 by linarith) (norm_nonneg (v i))
    have Msq := pow_le_pow_left₀ (norm_nonneg _) (bound i hi) 2
    exact ⟨by linarith [bound i hi], by nlinarith only [hsq, Msq],
      by nlinarith only [hsq, L], by nlinarith only [U2, hup, cross]⟩

theorem colored_product_chart {X ι : Type*} [PseudoMetricSpace X] [Fintype ι]
    (K m : ℕ) (color : ι → Fin K) (lo diam : ι → ℝ) (D : ℝ) (hD : 1 ≤ D)
    (disjoint : ∀ i j, i ≠ j → color i = color j →
      4*D*diam i < lo j ∨ 4*D*diam j < lo i)
    (d : ι → X → X → ℝ)
    (productSq : ∀ x y, dist x y ^ 2 = ∑ i, (d i x y)^2)
    (rangeD : ∀ i x y, 0 ≤ d i x y ∧ d i x y ≤ diam i ∧
      (0 < d i x y → lo i ≤ d i x y))
    (f : ι → X → EuclideanSpace ℝ (Fin m))
    (chart : ∀ i x y, d i x y ≤ dist (f i x) (f i y) ∧
      dist (f i x) (f i y) ≤ D*d i x y) :
    ∃ F : X → EuclideanSpace ℝ (Fin (K*m)), ∀ x y,
      Real.sqrt (5/12) * dist x y ≤ dist (F x) (F y) ∧
      dist (F x) (F y) ≤ (2*D) * Real.sqrt (5/12) * dist x y := by
  classical
  let fiber (c : Fin K) := Finset.univ.filter (fun i => color i = c)
  let block (x : X) (c : Fin K) := ∑ i ∈ fiber c, f i x
  let F (x : X) : EuclideanSpace ℝ (Fin (K*m)) :=
    WithLp.toLp 2 (fun t => block x (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2)
  have euSq {α : Type} [Fintype α] (z w : EuclideanSpace ℝ α) :
      dist z w ^ 2 = ∑ i, dist (z i) (w i) ^ 2 := by
    rw [EuclideanSpace.dist_eq]
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have total (w : ι → ℝ) : (∑ c, ∑ i ∈ fiber c, w i) = ∑ i, w i := by
    simp only [fiber, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  refine ⟨F, ?_⟩
  intro x y
  let v (i : ι) := f i x - f i y
  have hh (i : ι) : d i x y ≤ ‖v i‖ ∧ ‖v i‖ ≤ D*d i x y := by
    simpa only [dist_eq_norm, v] using chart i x y
  have posD : 0 ≤ D := by linarith
  have gap (i j : ι) (h : 4*D*diam i < lo j) (hj : 0 < d j x y) :
      4*‖v i‖ ≤ ‖v j‖ := by
    have L := (hh i).2.trans (mul_le_mul_of_nonneg_left (rangeD i x y).2.1 posD)
    linarith only [L, h, (rangeD j x y).2.2 hj, (hh j).1]
  have sep (c : Fin K) (i) (hi : i ∈ fiber c) (j) (hj : j ∈ fiber c) (hne : i ≠ j) :
      4*‖v i‖ ≤ ‖v j‖ ∨ 4*‖v j‖ ≤ ‖v i‖ := by
    by_cases hp : 0 < d i x y
    · by_cases hq : 0 < d j x y
      · have eqc := ((Finset.mem_filter.mp hi).2).trans ((Finset.mem_filter.mp hj).2).symm
        exact (disjoint i j hne eqc).imp (fun h => gap i j h hq) (fun h => gap j i h hp)
      · have he := le_antisymm (le_of_not_gt hq) (rangeD j x y).1
        exact Or.inr (by have H := (hh j).2; rw [he, mul_zero] at H; linarith [norm_nonneg (v i)])
    · have he := le_antisymm (le_of_not_gt hp) (rangeD i x y).1
      exact Or.inl (by have H := (hh i).2; rw [he, mul_zero] at H; linarith [norm_nonneg (v j)])
  have en (c : Fin K) :
      (5/12 : ℝ)*(∑ i ∈ fiber c, ‖v i‖^2) ≤ dist (block x c) (block y c)^2 ∧
      dist (block x c) (block y c)^2 ≤ (5/3 : ℝ)*(∑ i ∈ fiber c, ‖v i‖^2) := by
    have H := (color_energy v (fiber c) (∑ i, ‖v i‖)
      (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (fun i _ => Finset.single_le_sum (fun j _ => norm_nonneg (v j)) (Finset.mem_univ i))
      (sep c)).2.2
    simpa only [dist_eq_norm, block, v, Finset.sum_sub_distrib] using H
  have flattened : dist (F x) (F y)^2 = ∑ c, dist (block x c) (block y c)^2 := by
    rw [euSq]
    let g (t : Fin K × Fin m) := dist (block x t.1 t.2) (block y t.1 t.2)^2
    change (∑ t, g (finProdFinEquiv.symm t)) = _
    rw [finProdFinEquiv.symm.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun c _ => (euSq (block x c) (block y c)).symm)
  have hL : (5/12 : ℝ)*(dist x y)^2 ≤ dist (F x) (F y)^2 := calc
    _ ≤ (5/12 : ℝ)*(∑ i, ‖v i‖^2) := by
      rw [productSq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (rangeD i x y).1 (hh i).1 2
    _ = ∑ c, (5/12 : ℝ)*(∑ i ∈ fiber c, ‖v i‖^2) := by rw [← Finset.mul_sum, total]
    _ ≤ _ := by rw [flattened]; exact Finset.sum_le_sum fun c _ => (en c).1
  have hU : dist (F x) (F y)^2 ≤ (5/3 : ℝ)*(D^2*(dist x y)^2) := calc
    _ ≤ ∑ c, (5/3 : ℝ)*(∑ i ∈ fiber c, ‖v i‖^2) := by
      rw [flattened]; exact Finset.sum_le_sum fun c _ => (en c).2
    _ = (5/3 : ℝ)*(∑ i, ‖v i‖^2) := by rw [← Finset.mul_sum, total]
    _ ≤ (5/3 : ℝ)*(∑ i, (D*d i x y)^2) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hh i).2 2
    _ = _ := by simp only [productSq, mul_pow, Finset.mul_sum]
  have hs : Real.sqrt (5/12) ^ 2 = 5/12 := Real.sq_sqrt (by norm_num)
  constructor
  · have H : (Real.sqrt (5/12) * dist x y)^2 ≤ dist (F x) (F y)^2 := by
      rwa [mul_pow, hs]
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt (5/12) * dist x y),
      Real.sqrt_sq dist_nonneg] using Real.sqrt_le_sqrt H
  · have H : dist (F x) (F y)^2 ≤ ((2*D) * Real.sqrt (5/12) * dist x y)^2 := by
      simp only [mul_pow, hs]
      linarith only [hU]
    simpa only [Real.sqrt_sq dist_nonneg,
      Real.sqrt_sq (by positivity : 0 ≤ (2*D) * Real.sqrt (5/12) * dist x y)] using
      Real.sqrt_le_sqrt H

end ProductFold
```
