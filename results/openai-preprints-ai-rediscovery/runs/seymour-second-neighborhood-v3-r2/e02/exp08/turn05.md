```lean
open scoped Matrix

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
        by_cases e : k = i <;> simp [e]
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
      change (∑ k, ((R (x i) i)⁻¹ * x i k) * D k j) =
        (R (x i) i)⁻¹ * ∑ k, x i k * D k j
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = (1 : Matrix I I ℚ) i j := by
      by_cases h : i = j
      · subst j
        simp [(hd i).ne']
      · simp [h, hz i j (Finset.mem_univ _) (Ne.symm h)]

theorem pool_inverse_of_failure {I : Type} [Fintype I] [DecidableEq I]
    (M Y : Matrix I I ℚ) (hY : ∀ i j, 0 ≤ Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (hn : ¬ ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * (Y * M) k j) ≤ 0) :
    ∃ A : Matrix I I ℚ, (∀ i j, 0 ≤ A i j) ∧ A * M = 1 ∧ M * A = 1 := by
  obtain ⟨C, hC, hCD⟩ := pool_left_inverse (Y * M) hoff hn
  have hleft : (C * Y) * M = 1 := by rw [Matrix.mul_assoc, hCD]
  exact ⟨C * Y, fun i j => Finset.sum_nonneg fun k _ =>
    mul_nonneg (hC i k) (hY k j), hleft, mul_eq_one_comm.mp hleft⟩

theorem pool_of_standalone_certificate {I : Type} [Fintype I] [DecidableEq I]
    (M Y : Matrix I I ℚ) (hY : ∀ i j, 0 ≤ Y i j)
    (hoff : ∀ i j, j ≠ i → (Y * M) i j ≤ 0)
    (v : I → ℚ) (hv : ∃ i, 0 < v i)
    (hc : ∀ j, (∑ k, v k * M k j) ≤ 0) :
    ∃ x : I → ℚ, (∀ k, 0 ≤ x k) ∧ (∃ k, 0 < x k) ∧
        ∀ j, (∑ k, x k * (Y * M) k j) ≤ 0 := by
  classical
  by_contra hn
  obtain ⟨A, hA, _, hright⟩ := pool_inverse_of_failure M Y hY hoff hn
  let W : Matrix Unit I ℚ := fun _ j => v j
  have he : (W * M) * A = W := by
    rw [Matrix.mul_assoc, hright, Matrix.mul_one]
  obtain ⟨i, hi⟩ := hv
  have hle : ((W * M) * A) () i ≤ 0 :=
    Finset.sum_nonpos fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc k) (hA k i)
  rw [he] at hle
  exact (not_lt_of_ge hle) hi

noncomputable def poolingMatrix {V : Type} [Fintype V]
    (r : V → V → Prop) : Matrix V V ℚ := by
  classical
  exact fun i j => if r i j then 1 else if j ∈ secondNeighbors r i then -1 else 0

def poolingDelete {V : Type} (r : V → V → Prop) (z i j : V) : Prop :=
  i ≠ z ∧ j ≠ z ∧ r i j

theorem pool_deletion_offdiag {V : Type} [Fintype V]
    (r : V → V → Prop) (Y : Matrix V V ℚ)
    (hY : ∀ z i, 0 ≤ Y z i) (hpad : ∀ z, Y z z = 0)
    (hdel : ∀ z j, (∑ k, Y z k * poolingMatrix (poolingDelete r z) k j) ≤ 0) :
    ∀ z j, j ≠ z → (Y * poolingMatrix r) z j ≤ 0 := by
  classical
  intro z j hj
  apply le_trans _ (hdel z j)
  apply Finset.sum_le_sum
  intro k _
  by_cases hk : k = z
  · subst k
    simp [hpad]
  apply mul_le_mul_of_nonneg_left _ (hY z k)
  by_cases e : r k j
  · have ed : poolingDelete r z k j := ⟨hk, hj, e⟩
    simp [poolingMatrix, e, ed]
  have ed : ¬ poolingDelete r z k j := fun h => e h.2.2
  have mono : j ∈ secondNeighbors (poolingDelete r z) k → j ∈ secondNeighbors r k := by
    intro h
    obtain ⟨hne, _, u, ha, hb⟩ := (template_mem_secondNeighbors _ _ _).mp h
    exact (template_mem_secondNeighbors _ _ _).mpr ⟨hne, e, u, ha.2.2, hb.2.2⟩
  by_cases h : j ∈ secondNeighbors (poolingDelete r z) k
  · simp [poolingMatrix, e, ed, h, mono h]
  · by_cases g : j ∈ secondNeighbors r k <;> simp [poolingMatrix, e, ed, h, g]

theorem pool_fixed_deletions_iff {V : Type} [Fintype V]
    (r : V → V → Prop) (Y : Matrix V V ℚ)
    (hY : ∀ z i, 0 ≤ Y z i) (hrow : ∀ z, ∃ i, 0 < Y z i) (hpad : ∀ z, Y z z = 0)
    (hdel : ∀ z j, (∑ k, Y z k * poolingMatrix (poolingDelete r z) k j) ≤ 0) :
    (∃ x : V → ℚ, (∀ z, 0 ≤ x z) ∧ (∃ z, 0 < x z) ∧
        ∀ j, (∑ z, x z * (Y * poolingMatrix r) z j) ≤ 0) ↔
    (∃ v : V → ℚ, (∀ i, 0 ≤ v i) ∧ (∃ i, 0 < v i) ∧
        ∀ j, (∑ i, v i * poolingMatrix r i j) ≤ 0) := by
  classical
  constructor
  · rintro ⟨x, hx, ⟨z, hz⟩, hc⟩
    obtain ⟨i, hi⟩ := hrow z
    let X : Matrix Unit V ℚ := fun _ k => x k
    have hn (k j : V) : 0 ≤ x k * Y k j := mul_nonneg (hx k) (hY k j)
    refine ⟨(X * Y) (), fun j => Finset.sum_nonneg (fun k _ => hn k j), ⟨i, ?_⟩, ?_⟩
    · exact lt_of_lt_of_le (mul_pos hz hi)
        (Finset.single_le_sum (fun k _ => hn k i) (Finset.mem_univ z))
    · intro j
      change ((X * Y) * poolingMatrix r) () j ≤ 0
      rw [Matrix.mul_assoc]
      exact hc j
  · rintro ⟨v, _, hv, hc⟩
    exact pool_of_standalone_certificate _ Y hY (pool_deletion_offdiag r Y hY hpad hdel)
      v hv hc
```
