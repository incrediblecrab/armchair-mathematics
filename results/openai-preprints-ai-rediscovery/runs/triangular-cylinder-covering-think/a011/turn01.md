```lean
/-- A one-fold rounding test for a polyhedral mesh. Each cell has an early
cylinder, a late cylinder, and a repair cylinder for the gap between them.
A repair used by several cells pays for the union of their gaps, not their sum.
The rank weights can be the lengths between consecutive distinct thresholds. -/
theorem notP_of_mesh_gap_union_price
    {m n N : ℕ} {K : Set Space} (hK : IsConvexBody K)
    (V : Fin n → Finset Space)
    (hmesh : K ⊆ ⋃ j, convexHull ℝ (V j : Set Space))
    (c : Fin m → Cylinder) (hc : ∀ i, Convex ℝ (c i).base)
    (L R G : Fin n → Fin m) (a b : Fin m → ℕ)
    (hL : ∀ j, 0 < a (L j) → (V j : Set Space) ⊆ (c (L j)).carrier)
    (hR : ∀ j, b (R j) < N → (V j : Set Space) ⊆ (c (R j)).carrier)
    (hG : ∀ j, a (L j) < b (R j) → (V j : Set Space) ⊆ (c (G j)).carrier)
    (w : Fin N → ℝ) (hw : ∀ t, 0 ≤ w t) :
    let T := fun i : Fin m => (Finset.univ : Finset (Fin N)).filter fun t =>
      t.val < a i ∨ b i ≤ t.val ∨
        ∃ j : Fin n, G j = i ∧ a (L j) ≤ t.val ∧ t.val < b (R j)
    (∑ i, (∑ t ∈ T i, w t) * area (c i).base) <
      (∑ t, w t) * (minShadowArea K / 2) → ¬ P := by
  classical
  intro T hcheap hP
  have hconv (i : Fin m) : Convex ℝ (c i).carrier := by
    intro x hx y hy s t hs ht hst
    rcases hx with ⟨u, hu, r, rfl⟩
    rcases hy with ⟨v, hv, p, rfl⟩
    refine ⟨s • u + t • v, hc i hu hv hs ht hst, s*r + t*p, ?_⟩
    simp only [smul_add, smul_smul, add_smul] <;> abel
  let off (i : Fin m) : Cylinder :=
    { (c i) with
      base := ∅
      perpendicular := by simp
      measurable := MeasurableSet.empty
      finite_area := by simp }
  let d (t : Fin N) (i : Fin m) : Cylinder :=
    if t ∈ T i then c i else off i
  have cover (t : Fin N) : Covers K (d t) := by
    intro z hz
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hmesh hz)
    have takeCell (i : Fin m)
        (active : t.val < a i ∨ b i ≤ t.val ∨
          ∃ q : Fin n, G q = i ∧ a (L q) ≤ t.val ∧ t.val < b (R q))
        (vertices : (V j : Set Space) ⊆ (c i).carrier) :
        ∃ k, z ∈ (d t k).carrier := by
      have hi : t ∈ T i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, active⟩
      refine ⟨i, ?_⟩
      simpa only [d, if_pos hi] using (convexHull_min vertices (hconv i) hj)
    by_cases hl : t.val < a (L j)
    · exact takeCell (L j) (Or.inl hl) (hL j (lt_of_le_of_lt (Nat.zero_le _) hl))
    by_cases hr : b (R j) ≤ t.val
    · exact takeCell (R j) (Or.inr (Or.inl hr)) (hR j (lt_of_le_of_lt hr t.isLt))
    have h₁ := le_of_not_gt hl
    have h₂ := lt_of_not_ge hr
    exact takeCell (G j) (Or.inr (Or.inr ⟨j, rfl, h₁, h₂⟩))
      (hG j (lt_of_le_of_lt h₁ h₂))
  have row (i : Fin m) :
      (∑ t, w t * area (d t i).base) = (∑ t ∈ T i, w t) * area (c i).base := by
    have hf : (Finset.univ.filter fun t : Fin N => t ∈ T i) = T i := by
      ext t
      simp
    calc
      _ = ∑ t, if t ∈ T i then w t * area (c i).base else 0 := by
        apply Finset.sum_congr rfl
        intro t _
        by_cases ht : t ∈ T i
        · simp [d, ht]
        · simp [d, ht, off, area]
      _ = ∑ t ∈ (Finset.univ.filter fun t : Fin N => t ∈ T i),
            w t * area (c i).base := by rw [Finset.sum_filter]
      _ = _ := by rw [hf, Finset.sum_mul]
  have price : (∑ t, w t * totalArea (d t)) =
      ∑ i, (∑ t ∈ T i, w t) * area (c i).base := by
    unfold totalArea
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => row i
  have H := Finset.sum_le_sum (s := Finset.univ) fun t _ =>
    mul_le_mul_of_nonneg_left (hP K hK m (d t) (cover t)) (hw t)
  rw [← Finset.sum_mul, price] at H
  exact (not_lt_of_ge H) hcheap
```
