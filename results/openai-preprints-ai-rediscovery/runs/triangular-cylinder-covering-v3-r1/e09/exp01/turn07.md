```lean
#check geometric_hahn_banach_open
#check geometric_hahn_banach_open_point
#check Convex.affine_image
#check Convex.linear_image
#check isOpen_pi
#check isOpen_Ioi
#check Pi.single
#check Finset.univ_sum_single
#check Finset.sum_apply
#check Finset.sum_pos'
#check Pi.single_apply
#check exists_lt_of_csInf_lt

theorem triSep_weighted_cover
    {K : Set Space} (L : Fin 3 → Fin 3 → Space → ℝ)
    (w : (Fin 3 → Fin 3) → Fin 3 → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hs : ∀ j, ∑ i, w j i = 1)
    (hK : ∀ j x, x ∈ K → ∑ i, w j i * L i (j i) x ≤ 0) :
    ∀ x ∈ K, ∃ i, ∀ k, L i k x ≤ 0 := by
  classical
  intro x hx
  by_contra! h
  choose j hj using h
  have hp : ∃ i, 0 < w j i := by
    by_contra! hn
    have hz : ∀ i, w j i = 0 := fun i => le_antisymm (hn i) (hw j i)
    simpa [hz] using hs j
  obtain ⟨i, hi⟩ := hp
  have ht : 0 < ∑ k, w j k * L k (j k) x :=
    Finset.sum_pos' (fun k _ => mul_nonneg (hw j k) (hj k).le)
      ⟨i, Finset.mem_univ _, mul_pos hi (hj i)⟩
  exact ht.not_ge (hK j x hx)
```
