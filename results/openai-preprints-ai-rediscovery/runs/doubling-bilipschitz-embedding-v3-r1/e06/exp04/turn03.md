```lean
theorem boundary_reflector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a b : E) (hab : a ≠ b) :
    ∃ F : E → E, Isometry F ∧ F a = b ∧
      ∀ x : E, dist x a = dist x b → F x = x := by
  let v := a - b
  have hv : ‖v‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hab))
  let t (x : E) := (2 * inner ℝ (x - b) v - ‖v‖ ^ 2) / ‖v‖ ^ 2
  have hd (x y : E) : (t x - t y) * ‖v‖ ^ 2 = 2 * inner ℝ (x - y) v := by
    dsimp only [t]
    rw [← sub_div, div_mul_cancel₀ _ hv]
    simp only [inner_sub_left]
    ring
  refine ⟨fun x => x - t x • v, Isometry.of_dist_eq (fun x y => ?_), ?_, ?_⟩
  · have hs : (x - t x • v) - (y - t y • v) = (x - y) - (t x - t y) • v := by
      rw [sub_smul]
      abel
    simp only [dist_eq_norm, hs]
    have hsq : ‖(x - y) - (t x - t y) • v‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        real_inner_smul_right]
      linear_combination (t x - t y) * hd x y
    nlinarith only [hsq, norm_nonneg ((x - y) - (t x - t y) • v), norm_nonneg (x - y)]
  · have ht : t a = 1 := by
      change (2 * inner ℝ v v - ‖v‖ ^ 2) / ‖v‖ ^ 2 = 1
      rw [real_inner_self_eq_norm_sq, div_eq_iff hv]
      ring
    change a - t a • v = b
    rw [ht, one_smul]
    dsimp only [v]
    abel
  · intro x hx
    have he : x - a = (x - b) - v := by dsimp only [v]; abel
    have hx' : ‖(x - b) - v‖ ^ 2 = ‖x - b‖ ^ 2 := by
      rw [← he]
      simpa only [dist_eq_norm] using congrArg (fun r : ℝ => r ^ 2) hx
    rw [norm_sub_sq_real] at hx'
    have hz : 2 * inner ℝ (x - b) v - ‖v‖ ^ 2 = 0 := by linarith only [hx']
    simp [t, hz]

theorem boundary_align {V E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset V) (p q : V → E)
    (h : ∀ i ∈ s, ∀ j ∈ s, dist (p i) (p j) = dist (q i) (q j)) :
    ∃ F : E → E, Isometry F ∧ ∀ i ∈ s, F (p i) = q i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨id, isometry_id, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨F, hF, hFs⟩ := ih (fun u hu v hv =>
      h u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv))
    by_cases he : F (p i) = q i
    · refine ⟨F, hF, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact he
      · exact hFs _ hj
    · obtain ⟨G, hG, hGi, hfix⟩ := boundary_reflector _ _ he
      refine ⟨G ∘ F, hG.comp hF, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hGi
      · change G (F (p j)) = q j
        rw [hFs j hj]
        apply hfix
        calc
          dist (q j) (F (p i)) = dist (F (p j)) (F (p i)) := by rw [hFs j hj]
          _ = dist (p j) (p i) := hF.dist_eq _ _
          _ = dist (q j) (q i) :=
            h j (Finset.mem_insert_of_mem hj) i (Finset.mem_insert_self _ _)

theorem boundary_patch {V E : Type*} [DecidableEq V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s t : Finset V) (p q : V → E)
    (h : ∀ i ∈ s ∩ t, ∀ j ∈ s ∩ t,
      dist (q i) (q j) ^ 2 = dist (p i) (p j) ^ 2) :
    ∃ r : V → E, (∀ i ∈ s, r i = p i) ∧
      ∀ i ∈ t, ∀ j ∈ t, dist (r i) (r j) = dist (q i) (q j) := by
  obtain ⟨F, hF, hf⟩ := boundary_align (s ∩ t) q p (by
    intro i hi j hj
    nlinarith only [h i hi j hj, dist_nonneg (x := p i) (y := p j),
      dist_nonneg (x := q i) (y := q j)])
  let r (i : V) := if i ∈ s then p i else F (q i)
  have ht (i : V) (hi : i ∈ t) : r i = F (q i) := by
    by_cases hs : i ∈ s
    · simpa only [r, if_pos hs] using (hf i (Finset.mem_inter.mpr ⟨hs, hi⟩)).symm
    · simp [r, hs]
  refine ⟨r, fun i hi => by simp [r, hi], ?_⟩
  intro i hi j hj
  rw [ht i hi, ht j hj, hF.dist_eq]
```
