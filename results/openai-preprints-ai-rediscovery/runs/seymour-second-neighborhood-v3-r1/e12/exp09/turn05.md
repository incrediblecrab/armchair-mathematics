```lean
namespace MinimumArcPruning

open Matrix _root_.Problem.Problem

variable {V : Type} [Fintype V]

noncomputable def mat (r : V → V → Prop) : Matrix V V ℚ :=
  fun i j => (signedNeighbor r i j : ℚ)

def Strict (r : V → V → Prop) : Prop :=
  ∃ w : V → ℚ, (∀ j, 0 < w j) ∧ ∀ i, 0 < (mat r *ᵥ w) i

private theorem cover_mem (r : V → V → Prop) (U : Finset V) (j : V) :
    j ∈ PrivateCut.cover r U ↔ j ∈ U ∨ ∃ t ∈ U, r t j := by
  classical
  simp [PrivateCut.cover, firstNeighbors]

theorem score_eq (r : V → V → Prop) (hr : IsOriented r) (z : V → ℚ) (i : V) :
    (mat r *ᵥ z) i =
      2 * (firstNeighbors r i).sum z - (PrivateCut.cover r (firstNeighbors r i)).sum z := by
  classical
  have ind (U : Finset V) : (∑ j : V, if j ∈ U then z j else 0) = U.sum z := by
    have hf : Finset.univ.filter (fun j => j ∈ U) = U := by ext; simp
    rw [← Finset.sum_filter, hf]
  have term (j : V) : mat r i j * z j =
      2 * (if j ∈ firstNeighbors r i then z j else 0) -
        (if j ∈ PrivateCut.cover r (firstNeighbors r i) then z j else 0) := by
    have hcov : j ∈ PrivateCut.cover r (firstNeighbors r i) ↔
        r i j ∨ ∃ t, r i t ∧ r t j := by
      rw [cover_mem]
      simp [firstNeighbors]
    simp only [hcov]
    simp only [mat, signedNeighbor, firstNeighbors, secondNeighbors, Finset.mem_filter,
      Finset.mem_univ, true_and]
    by_cases ha : r i j
    · simp [ha] <;> ring
    by_cases hp : ∃ t, r i t ∧ r t j
    · have hn : j ≠ i := by
        rintro rfl
        obtain ⟨t, hit, hti⟩ := hp
        exact hr.asymmetric hit hti
      simp [ha, hp, hn]
    · simp [ha, hp]
  change (∑ j, mat r i j * z j) = _
  simp_rw [term]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ind, ind]

set_option maxHeartbeats 800000 in
theorem full_and_proper [DecidableEq V] (r : V → V → Prop) (hr : IsOriented r)
    (strict : Strict r)
    (minimal : ∀ s : V → V → Prop, (∀ a b, s a b → r a b) →
      (∃ a b, r a b ∧ ¬ s a b) → ¬ Strict s)
    (B : Matrix V V ℚ) (hMB : mat r * B = 1) (hB : ∀ j k, 0 ≤ B j k) :
    (∀ i k, (if i = k then (1 : ℚ) else 0) +
      ∑ j ∈ PrivateCut.cover r (firstNeighbors r i), B j k =
      2 * ∑ j ∈ firstNeighbors r i, B j k) ∧
    (∀ i (U : Finset V), U ⊆ firstNeighbors r i → U ≠ firstNeighbors r i →
      ∀ k, 2 * ∑ j ∈ U, B j k ≤ ∑ j ∈ PrivateCut.cover r U, B j k) := by
  classical
  have col (k a : V) : (mat r *ᵥ (fun t => B t k)) a =
      if a = k then 1 else 0 := by
    change (mat r * B) a k = _
    rw [hMB, Matrix.one_apply]
  constructor
  · intro i k
    have h := col k i
    rw [score_eq r hr] at h
    linarith only [h]
  · intro i U hUF hne k
    by_contra! hbad
    let s (a b : V) := r a b ∧ (a ≠ i ∨ b ∈ U)
    have sub (a b : V) (hab : s a b) : r a b := hab.1
    have hs : IsOriented s :=
      ⟨fun a haa => hr.loopless a haa.1,
        fun {a b} hab hba => hr.asymmetric hab.1 hba.1⟩
    have hF : firstNeighbors s i = U := by
      ext t
      simp only [firstNeighbors, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ht
        exact ht.2.resolve_left (fun h => h rfl)
      · intro ht
        exact ⟨by simpa [firstNeighbors] using hUF ht, Or.inr ht⟩
    have hF' (a : V) (ha : a ≠ i) : firstNeighbors s a = firstNeighbors r a := by
      ext t
      simp [firstNeighbors, s, ha]
    have missing : ∃ a b, r a b ∧ ¬ s a b := by
      by_contra! hall
      apply hne
      refine Finset.Subset.antisymm hUF ?_
      intro t ht
      rw [← hF]
      simpa [firstNeighbors] using hall i t (by simpa [firstNeighbors] using ht)
    have cov (A : Finset V) : PrivateCut.cover s A ⊆ PrivateCut.cover r A := by
      intro t ht
      rw [cover_mem] at ht ⊢
      rcases ht with h | ⟨u, hu, hut⟩
      · exact Or.inl h
      · exact Or.inr ⟨u, hu, sub u t hut⟩
    have bound (a : V) (z : V → ℚ) (hz : ∀ j, 0 ≤ z j) :
        2 * (firstNeighbors s a).sum z - (PrivateCut.cover r (firstNeighbors s a)).sum z ≤
          (mat s *ᵥ z) a := by
      rw [score_eq s hs]
      exact sub_le_sub_left
        (Finset.sum_le_sum_of_subset_of_nonneg (cov _) (fun j _ _ => hz j)) _
    have away (a : V) (ha : a ≠ i) (z : V → ℚ) (hz : ∀ j, 0 ≤ z j) :
        (mat r *ᵥ z) a ≤ (mat s *ᵥ z) a := by
      have h := bound a z hz
      rwa [hF' a ha, ← score_eq r hr] at h
    let v : V → ℚ := fun t => B t k
    have hv (t : V) : 0 ≤ v t := hB t k
    have hon : 0 < (mat s *ᵥ v) i := by
      have h := bound i v hv
      rw [hF] at h
      exact (sub_pos.mpr hbad).trans_le h
    obtain ⟨w, hw, hgw⟩ := strict
    let c := (|(mat s *ᵥ w) i| + 1) / (mat s *ᵥ v) i
    have hc : 0 ≤ c := div_nonneg (by positivity) hon.le
    let x (t : V) := w t + c * v t
    have value (a : V) : (mat s *ᵥ x) a = (mat s *ᵥ w) a + c * (mat s *ᵥ v) a := by
      change (∑ j, mat s a j * (w j + c * v j)) =
        (∑ j, mat s a j * w j) + c * (∑ j, mat s a j * v j)
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    apply minimal s sub missing
    refine ⟨x, fun j => add_pos_of_pos_of_nonneg (hw j) (mul_nonneg hc (hv j)), fun a => ?_⟩
    rw [value]
    by_cases ha : a = i
    · subst a
      have he : c * (mat s *ᵥ v) i = |(mat s *ᵥ w) i| + 1 := div_mul_cancel₀ _ hon.ne'
      rw [he]
      linarith only [neg_le_abs ((mat s *ᵥ w) i)]
    · have hzero : 0 ≤ (mat r *ᵥ v) a := by
        change 0 ≤ (mat r *ᵥ (fun t => B t k)) a
        rw [col]
        split <;> norm_num
      exact add_pos_of_pos_of_nonneg
        ((hgw a).trans_le (away a ha w (fun t => (hw t).le)))
        (mul_nonneg hc (hzero.trans (away a ha v hv)))

end MinimumArcPruning
```
