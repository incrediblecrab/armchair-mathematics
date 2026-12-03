```lean
open scoped Matrix

-- If nonnegative pooling fails for a matrix with nonpositive off-diagonal
-- entries, elimination constructs a nonnegative left inverse.
private theorem pool_left_inverse {I : Type} [Fintype I] [DecidableEq I]
    (D : Matrix I I ℚ) (hoff : ∀ i j, j ≠ i → D i j ≤ 0)
    (hn : ¬ ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * D k j) ≤ 0) :
    ∃ C : Matrix I I ℚ, (∀ i j, 0 ≤ C i j) ∧ C * D = 1 := by
  classical
  let R (x : I → ℚ) (j : I) := ∑ k, x k * D k j
  have pos (i : I) (x : I → ℚ) (hx : ∀ k, 0 ≤ x k) (hi : 0 < x i)
      (ho : ∀ j, j ≠ i → R x j ≤ 0) : 0 < R x i := by
    by_contra! h
    apply hn
    refine ⟨x, hx, ⟨i, hi⟩, fun j => ?_⟩
    by_cases e : j = i
    · subst j
      exact h
    · exact ho j e
  have elim (s : Finset I) : ∀ i : I, ∃ x : I → ℚ,
      (∀ k, 0 ≤ x k) ∧ 0 < x i ∧ (∀ j, j ≠ i → R x j ≤ 0) ∧
      ∀ j ∈ s, j ≠ i → R x j = 0 := by
    induction s using Finset.induction_on with
    | empty =>
      intro i
      refine ⟨fun k => if k = i then 1 else 0, ?_, by simp, ?_, by simp⟩
      · intro k
        split <;> norm_num
      · intro j h
        simpa [R, ite_mul] using hoff i j h
    | @insert p s hp ih =>
      intro i
      obtain ⟨u, hu, hup, huo, huz⟩ := ih p
      by_cases e : i = p
      · subst i
        refine ⟨u, hu, hup, huo, ?_⟩
        intro j hj hne
        exact huz j ((Finset.mem_insert.mp hj).resolve_left hne) hne
      · obtain ⟨x, hx, hxi, hxo, hxz⟩ := ih i
        let d := R u p
        let t := -R x p
        have hd : 0 < d := pos p u hu hup huo
        have ht : 0 ≤ t := neg_nonneg.mpr (hxo p (Ne.symm e))
        let w (k : I) := d * x k + t * u k
        have hw (j : I) : R w j = d * R x j + t * R u j := by
          simp only [w, R, add_mul, Finset.sum_add_distrib, mul_assoc, Finset.mul_sum]
        have hwp : R w p = 0 := by
          rw [hw]
          dsimp [t, d]
          ring
        refine ⟨w, fun k => add_nonneg (mul_nonneg hd.le (hx k))
          (mul_nonneg ht (hu k)), add_pos_of_pos_of_nonneg (mul_pos hd hxi)
          (mul_nonneg ht (hu i)), ?_, ?_⟩
        · intro j hji
          by_cases ej : j = p
          · subst j
            exact hwp.le
          · rw [hw]
            exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd.le (hxo j hji))
              (mul_nonpos_of_nonneg_of_nonpos ht (huo j ej))
        · intro j hj hji
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact hwp
          · have hjp : j ≠ p := fun h => hp (h ▸ hj)
            rw [hw, hxz j hj hji, huz j hj hjp]
            ring
  choose x hx hi ho hz using elim Finset.univ
  have hd (i : I) := pos i (x i) (hx i) (hi i) (ho i)
  let C : Matrix I I ℚ := fun i k => (R (x i) i)⁻¹ * x i k
  refine ⟨C, fun i k => mul_nonneg (inv_nonneg.mpr (hd i).le) (hx i k), ?_⟩
  ext i j
  calc
    (C * D) i j = (R (x i) i)⁻¹ * R (x i) j := by
      simp only [Matrix.mul_apply, C, R, mul_assoc, Finset.mul_sum]
    _ = (1 : Matrix I I ℚ) i j := by
      by_cases h : i = j
      · subst j
        simp [(hd i).ne']
      · simp [Matrix.one_apply, h, hz i j (Finset.mem_univ _) (Ne.symm h)]

-- Y is any fixed choice of one padded certificate per deletion. A known
-- standalone certificate suffices; no special selection of the rows is needed.
theorem pool_of_standalone_certificate {I : Type} [Fintype I] [DecidableEq I]
    (M Y : Matrix I I ℚ) (hY : ∀ i j, 0 ≤ Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (v : I → ℚ) (hv : ∃ i, 0 < v i)
    (hc : ∀ j, (∑ k, v k * M k j) ≤ 0) :
    ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * (Y * M) k j) ≤ 0 := by
  classical
  by_contra hn
  obtain ⟨C, hC, hCD⟩ := pool_left_inverse (Y * M) hoff hn
  have hleft : (C * Y) * M = 1 := by rw [Matrix.mul_assoc, hCD]
  have hright : M * (C * Y) = 1 := mul_eq_one_comm.mp hleft
  have hCY (i j : I) : 0 ≤ (C * Y) i j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hC i k) (hY k j)
  let W : Matrix Unit I ℚ := fun _ j => v j
  have he : (W * M) * (C * Y) = W := by
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  obtain ⟨i, hi⟩ := hv
  have hle : ((W * M) * (C * Y)) () i ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc k) (hCY k i)
  rw [he] at hle
  exact (not_lt_of_ge hle) hi
```
