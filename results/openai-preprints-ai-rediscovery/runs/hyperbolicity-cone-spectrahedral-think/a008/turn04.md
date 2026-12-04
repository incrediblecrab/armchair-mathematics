```lean
private theorem energy_regroup {α β : Type} [Fintype α] [Fintype β]
    (v : α → ℝ) (T : β → α → α → ℝ) :
    (∑ a, v a * (∑ b, (∑ k, T k a b) * v b)) =
      ∑ k, ∑ a, ∑ b, v a * (T k a b * v b) := by
  calc
    _ = ∑ a, ∑ k, ∑ b, v a * (T k a b * v b) := by
      apply Finset.sum_congr rfl
      intro a _
      simp only [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

open Matrix in
set_option maxHeartbeats 1800000 in
theorem orthant_spectrahedral_subspace_model {ι : Type} [Fintype ι]
    (K : Set (ι → ℝ)) (hK : IsSpectrahedral K)
    (ho : ∀ x : ι → ℝ, (∀ i, 0 ≤ x i) → x ∈ K) :
    ∃ N : ℕ, 0 < N ∧ ∃ U : Submodule ℝ (ι → Fin N → ℝ),
      Module.finrank ℝ U ≤ N ∧
      ∀ x : ι → ℝ, x ∈ K ↔
        ∀ u ∈ U, 0 ≤ ∑ i, x i * (∑ k, (u i k) ^ 2) := by
  classical
  obtain ⟨N, hN, A, hA, hKA⟩ := hK
  have ht (B : Matrix (Fin N) (Fin N) ℝ) : B.conjTranspose = B.transpose := by
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have pos (i : ι) : (A i).PosSemidef := by
    let x : ι → ℝ := fun j => if j = i then 1 else 0
    have hx := ho x (by intro j; by_cases h : j = i <;> simp [x, h])
    rw [hKA] at hx
    change (∑ j, x j • A j).PosSemidef at hx
    have he : (∑ j, x j • A j) = A i := by
      rw [Finset.sum_eq_single i]
      · simp [x]
      · intro j _ hji
        simp [x, hji]
      · simp
    rwa [he] at hx
  have gram (i : ι) :
      ∃ B : Matrix (Fin N) (Fin N) ℝ, A i = B.transpose * B := by
    have hi := pos i
    suffices h : ∃ B : Matrix (Fin N) (Fin N) ℝ, A i = B.conjTranspose * B by
      simpa only [ht] using h
    first
    | exact Matrix.posSemidef_iff_eq_conjTranspose_mul_self.mp hi
    | exact (Matrix.posSemidef_iff_eq_conjTranspose_mul_self _).mp hi
    | exact hi.exists_eq_conjTranspose_mul_self
    | simp only [ht]
      exact Matrix.posSemidef_iff_eq_transpose_mul_self.mp hi
    | exact?
  choose B hB using gram
  let L : (Fin N → ℝ) →ₗ[ℝ] (ι → Fin N → ℝ) :=
    { toFun := fun v i k => ∑ a, B i k a * v a
      map_add' := by
        intro v w
        funext i k
        change (∑ a, B i k a * (v a + w a)) = _ + _
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c v
        funext i k
        change (∑ a, B i k a * (c * v a)) = c * (∑ a, B i k a * v a)
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring }
  have entry (i : ι) (a b : Fin N) : A i a b = ∑ k, B i k a * B i k b := by
    rw [hB i]
    rfl
  have square (i : ι) (v : Fin N → ℝ) :
      (∑ a, v a * (∑ b, A i a b * v b)) = ∑ k, (L v i k) ^ 2 := by
    simp only [entry]
    rw [energy_regroup v (fun k a b => B i k a * B i k b)]
    apply Finset.sum_congr rfl
    intro k _
    change (∑ a, ∑ b, v a * (B i k a * B i k b * v b)) =
      (∑ a, B i k a * v a) ^ 2
    rw [pow_two, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have energy (x : ι → ℝ) (v : Fin N → ℝ) :
      dotProduct v ((∑ i, x i • A i).mulVec v) =
        ∑ i, x i * (∑ k, (L v i k) ^ 2) := by
    change (∑ a, v a * (∑ b, (∑ i, x i • A i) a b * v b)) = _
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [energy_regroup v (fun i a b => x i * A i a b)]
    apply Finset.sum_congr rfl
    intro i _
    rw [← square i v]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  have herm (x : ι → ℝ) : (∑ i, x i • A i).IsHermitian := by
    change (∑ i, x i • A i).conjTranspose = _
    rw [ht]
    apply Matrix.ext
    intro a b
    simp only [Matrix.transpose_apply, Matrix.sum_apply, Matrix.smul_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [show A i b a = A i a b from congrFun (congrFun (hA i) a) b]
  have test {M : Matrix (Fin N) (Fin N) ℝ} (hs : M.IsHermitian) :
      M.PosSemidef ↔ ∀ v : Fin N → ℝ, 0 ≤ dotProduct v (M.mulVec v) := by
    have hstar (v : Fin N → ℝ) : star v = v := by
      funext a
      rfl
    suffices h : M.PosSemidef ↔
        ∀ v : Fin N → ℝ, 0 ≤ dotProduct (star v) (M.mulVec v) by
      simpa only [hstar] using h
    constructor
    · intro h v
      first
      | exact h.dotProduct_mulVec_nonneg v
      | exact h.2 v
      | exact?
    · intro h
      first
      | exact Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hs h
      | exact Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hs, h⟩
      | exact ⟨hs, h⟩
      | exact?
  refine ⟨N, hN, L.range, ?_, ?_⟩
  · calc
      Module.finrank ℝ L.range ≤ Module.finrank ℝ (Fin N → ℝ) := by
        first | exact LinearMap.finrank_range_le L | exact?
      _ = N := by simp
  · intro x
    rw [hKA]
    change (∑ i, x i • A i).PosSemidef ↔ _
    rw [test (herm x)]
    constructor
    · intro h u hu
      obtain ⟨v, rfl⟩ := hu
      simpa only [energy] using h v
    · intro h v
      rw [energy]
      exact h (L v) ⟨v, rfl⟩
```
