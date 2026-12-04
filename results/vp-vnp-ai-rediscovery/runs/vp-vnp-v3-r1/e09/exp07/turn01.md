```lean
theorem tri_uncovered_port {m : ℕ} (ports : Fin m → Finset (Fin m × Fin 3))
    (hd : ∀ i, (ports i).card ≤ 2) (s : Finset (Fin m)) (hs : s.Nonempty) :
    ∃ i ∈ s, ∃ j : Fin 3, (i,j) ∉ s.biUnion ports := by
  classical
  by_contra! h
  have hsub : s ×ˢ (Finset.univ : Finset (Fin 3)) ⊆ s.biUnion ports := by
    rintro ⟨i,j⟩ hij
    exact h i (Finset.mem_product.mp hij).1 j
  have h₁ := Finset.card_le_card hsub
  have h₂ : (s.biUnion ports).card ≤ ∑ _i ∈ s, 2 :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => hd i)
  simp at h₁ h₂
  have hp := Finset.card_pos.mpr hs
  omega

theorem tri_diag_independent {K : Type} [Field K] {m : ℕ}
    (ports : Fin m → Finset (Fin m × Fin 3)) (hd : ∀ i, (ports i).card ≤ 2)
    (D : Fin m → (Fin m × Fin 3) → K)
    (hD : ∀ i w, w ∉ ports i → D i w = 0) :
    LinearIndependent K
      (fun (i : Fin m) (w : Fin m × Fin 3) => (if w.1 = i then 1 else 0) - D i w) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  by_contra hi
  let s := Finset.univ.filter (fun a => c a ≠ 0)
  have his : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
  obtain ⟨k, hk, j, hj⟩ := tri_uncovered_port ports hd s ⟨i, his⟩
  have hz (a : Fin m) : c a * D a (k,j) = 0 := by
    by_cases ha : c a = 0
    · simp [ha]
    · have has : a ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
      have hn : (k,j) ∉ ports a := fun hw => hj (Finset.mem_biUnion.mpr ⟨a, has, hw⟩)
      simp [hD a _ hn]
  have he := congrFun hc (k,j)
  have hk0 : c k = 0 := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, hz, mul_ite] using he
  exact (Finset.mem_filter.mp hk).2 hk0

#check LinearIndependent.of_comp
#check LinearIndependent.fintype_card_le_finrank
#check Fintype.bijective_iff_surjective_and_card
#check Fintype.bijective_iff_surjective_and_card_le
#check Fintype.bijective_iff_injective_and_card
```
