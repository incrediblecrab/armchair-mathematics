```lean
namespace PooledSupport

variable {H T V : Type} [Fintype H] [Fintype T] [Fintype V]

-- The absolute values of a signed dependence are explicit gluing coefficients.
-- Cancellation is only required on the selected heads, not on all columns.
theorem abs_glues (e : H ↪ V) (R : Matrix H V ℚ)
    (hoff : ∀ i j, j ≠ e i → R i j ≤ 0) (l : H → ℚ)
    (hcancel : ∀ i, (∑ k, l k * R k (e i)) = 0) (j : V) :
    (∑ k, |l k| * R k j) ≤ 0 := by
  classical
  by_cases hj : ∃ i, j = e i
  · obtain ⟨i,rfl⟩ := hj
    by_cases hi : 0 ≤ l i
    · calc
        _ ≤ ∑ k, l k * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonneg hi]
          · exact mul_le_mul_of_nonpos_right (le_abs_self _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := hcancel i
    · calc
        _ ≤ ∑ k, -(l k) * R k (e i) := by
          apply Finset.sum_le_sum
          intro k _
          by_cases hki : k = i
          · subst k
            rw [abs_of_nonpos (le_of_lt (lt_of_not_ge hi))]
          · exact mul_le_mul_of_nonpos_right (neg_le_abs _)
              (hoff k _ fun h => hki (e.injective h.symm))
        _ = 0 := by simp only [neg_mul, Finset.sum_neg_distrib, hcancel i, neg_zero]
  · exact Finset.sum_nonpos fun k _ =>
      mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (hoff k j fun h => hj ⟨k,h⟩)

theorem small_support_glues (e : H ↪ V) (Y : Matrix H T ℚ) (M : Matrix T V ℚ)
    (hoff : ∀ i j, j ≠ e i → (Y * M) i j ≤ 0)
    (hsize : Fintype.card T < Fintype.card H) :
    ∃ c : H → ℚ, (∀ i, 0 ≤ c i) ∧ (∃ i, 0 < c i) ∧
      ∀ j, (∑ i, c i * (Y * M) i j) ≤ 0 := by
  classical
  let f := Matrix.vecMulLinear Y
  have hn : ¬ Function.Injective f := by
    intro hi
    have hfr : Module.finrank ℚ (H → ℚ) ≤ Module.finrank ℚ (T → ℚ) := by
      first
      | exact LinearMap.finrank_le_finrank_of_injective hi
      | exact LinearMap.finrank_le_finrank_of_injective f hi
    exact hsize.not_ge (by simpa using hfr)
  unfold Function.Injective at hn
  push_neg at hn
  obtain ⟨u,v,he,huv⟩ := hn
  let l := u - v
  have hl : Matrix.vecMul l Y = 0 := by
    change f (u - v) = 0
    rw [map_sub, he, sub_self]
  have h0 : ∃ i, l i ≠ 0 := by
    by_contra! h
    exact huv (funext fun i => sub_eq_zero.mp (h i))
  have hz : Matrix.vecMul l (Y * M) = 0 := by
    rw [← Matrix.vecMul_vecMul, hl]
    simp
  obtain ⟨i,hi⟩ := h0
  exact ⟨fun k => |l k|, fun k => abs_nonneg _, ⟨i, abs_pos.mpr hi⟩,
    abs_glues e (Y*M) hoff l (fun k => congrFun hz (e k))⟩

-- Both a deletion embedding and the identity embedding for a common-head
-- pruning preserve every surviving incoming arc at the unmodified target b.
theorem surviving_entry {W : Type} [Fintype W] (p : W ↪ V)
    (r : V → V → Prop) (s : W → W → Prop)
    (hsub : ∀ a b, s a b → r (p a) (p b)) (a b : W)
    (hcol : ∀ u, r (p u) (p b) → s u b) :
    Problem.signedNeighbor r (p a) (p b) ≤ Problem.signedNeighbor s a b := by
  classical
  have hf : p b ∈ firstNeighbors r (p a) ↔ b ∈ firstNeighbors s a := by
    simpa [firstNeighbors] using (show r (p a) (p b) ↔ s a b from ⟨hcol a,hsub a b⟩)
  have hs : b ∈ secondNeighbors s a → p b ∈ secondNeighbors r (p a) := by
    simp only [secondNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨hne,hn,u,hu,hb⟩
    exact ⟨fun he => hne (p.injective he), fun he => hn (hcol a he),
      p u, hsub a u hu, hsub u b hb⟩
  simp only [Problem.signedNeighbor, hf]
  by_cases hb : b ∈ secondNeighbors s a
  · simp [hb, hs hb]
  · by_cases hp : p b ∈ secondNeighbors r (p a) <;> simp [hb,hp]

theorem notP_of_constant_gap {r : V → V → Prop} [Nonempty V]
    (hr : IsOriented r) (x : V → ℤ) (hx : ∀ i, 0 < x i)
    (hgap : ∀ i, 0 < ∑ j, Problem.signedNeighbor r i j * x j) : ¬ P := by
  classical
  apply Problem.notP_of_weighted_gap hr (fun i => (x i).toNat)
    (fun i => Int.toNat_pos.mpr (hx i))
  intro i
  have hs (s : Finset V) :
      (∑ j, (if j ∈ s then (1:ℤ) else 0) * x j) = ∑ j ∈ s, x j := by
    simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
    simp
  have hi := hgap i
  simp only [Problem.signedNeighbor, sub_mul, Finset.sum_sub_distrib, hs] at hi
  have hn : ∀ s : Finset V, ((∑ j ∈ s, (x j).toNat : ℕ) : ℤ) = ∑ j ∈ s, x j := by
    intro s
    simp [Int.toNat_of_nonneg (hx _).le]
  exact_mod_cast (show ((∑ j ∈ secondNeighbors r i, (x j).toNat : ℕ) : ℤ) <
      ((∑ j ∈ firstNeighbors r i, (x j).toNat : ℕ) : ℤ) by
        simpa only [hn] using sub_pos.mp hi)

end PooledSupport
```
