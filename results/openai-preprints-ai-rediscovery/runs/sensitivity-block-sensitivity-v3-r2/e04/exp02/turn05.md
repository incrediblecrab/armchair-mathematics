```lean
def tripleTerm {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) (i : I) : Prop :=
  (∀ k, x (i, k) = true) ∧ (∀ j, ∀ k ∈ N i j, x (j, k) = false)

noncomputable def tripleFun {I : Type} (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) : Bool :=
  if ∃ i, tripleTerm N x i then true else false

noncomputable def tripleCert {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (i : I) : Finset (I × Fin 3) :=
  Finset.univ.filter fun p => p.1 = i ∨ p.2 ∈ N i p.1

theorem triple_reject_block_le {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) (hx : tripleFun N x = false) :
    blockSensitivityAt (tripleFun N) x ≤ Fintype.card I := by
  classical
  have hn (i : I) (ht : tripleTerm N x i) : False := by
    have H : ∃ j, tripleTerm N x j := ⟨i, ht⟩
    simp [tripleFun, H] at hx
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · have hex (B : ↥blocks) : ∃ i, tripleTerm N (flip x B.val) i := by
      by_contra hno
      apply (h.2 B.val B.property).2
      rw [hx]
      simp [tripleFun, hno]
    choose g hg using hex
    have hG : Function.Injective g := by
      intro A B he
      by_contra hne
      have hd := h.1 A.val A.property B.val B.property (fun e => hne (Subtype.ext e))
      have ha : tripleTerm N (flip x A.val) (g B) := he ▸ hg A
      have hb := hg B
      have back (p : I × Fin 3) (b : Bool)
          (hA : flip x A.val p = b) (hB : flip x B.val p = b) : x p = b := by
        by_cases hp : p ∈ A.val
        · have hp' : p ∉ B.val := Finset.disjoint_left.mp hd hp
          simpa [flip, hp'] using hB
        · simpa [flip, hp] using hA
      exact hn (g B) ⟨fun k => back _ _ (ha.1 k) (hb.1 k),
        fun j k hk => back _ _ (ha.2 j k hk) (hb.2 j k hk)⟩
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hG
  · exact Nat.zero_le _

theorem triple_accept_block_le {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (x : I × Fin 3 → Bool) (i : I) (ht : tripleTerm N x i) :
    blockSensitivityAt (tripleFun N) x ≤ (tripleCert N i).card := by
  classical
  have hx : tripleFun N x = true := by simp [tripleFun, show ∃ j, tripleTerm N x j from ⟨i, ht⟩]
  unfold blockSensitivityAt
  apply Finset.sup_le
  intro blocks _
  split_ifs with h
  · have hex (B : ↥blocks) : ∃ p ∈ B.val, p ∈ tripleCert N i := by
      by_contra! hno
      have back (p : I × Fin 3) (hp : p.1 = i ∨ p.2 ∈ N i p.1) :
          flip x B.val p = x p := by
        have hmem : p ∈ tripleCert N i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
        have hnot : p ∉ B.val := fun hB => hno p hB hmem
        simp [flip, hnot]
      have ht' : tripleTerm N (flip x B.val) i := by
        constructor
        · intro k
          rw [back (i,k) (Or.inl rfl)]
          exact ht.1 k
        · intro j k hk
          rw [back (j,k) (Or.inr hk)]
          exact ht.2 j k hk
      apply (h.2 B.val B.property).2
      rw [hx]
      simp [tripleFun, show ∃ j, tripleTerm N (flip x B.val) j from ⟨i, ht'⟩]
    choose g hg hmem using hex
    let G : ↥blocks → ↥(tripleCert N i) := fun B => ⟨g B, hmem B⟩
    have hG : Function.Injective G := by
      intro A B he
      have he' : g A = g B := congrArg Subtype.val he
      by_contra hne
      exact Finset.disjoint_left.mp
        (h.1 _ A.property _ B.property (fun e => hne (Subtype.ext e)))
        (hg A) (he'.symm ▸ hg B)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective G hG
  · exact Nat.zero_le _

theorem triple_cert_sensitivity {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (hdiag : ∀ i, N i i = ∅) (i : I) :
    ∃ x, tripleFun N x = true ∧ (tripleCert N i).card ≤ sensitivityAt (tripleFun N) x := by
  classical
  let x : I × Fin 3 → Bool := fun p => decide (p.1 = i)
  have ht : tripleTerm N x i := by
    constructor
    · simp [x]
    · intro j k hk
      have hji : j ≠ i := by rintro rfl; simp [hdiag] at hk
      simp [x, hji]
  have hx : tripleFun N x = true := by simp [tripleFun, show ∃ j, tripleTerm N x j from ⟨i, ht⟩]
  refine ⟨x, hx, Finset.card_le_card ?_⟩
  intro p hp
  obtain ⟨j, k⟩ := p
  have hc : j = i ∨ k ∈ N i j := (Finset.mem_filter.mp hp).2
  have hn : ¬ ∃ l, tripleTerm N (flip x {(j,k)}) l := by
    rintro ⟨l, hl⟩
    have hli : l = i := by
      by_contra hne
      obtain ⟨k', hk'⟩ := exists_ne k
      have := hl.1 k'
      simp [flip, x, hk', hne] at this
    subst l
    rcases hc with rfl | hk
    · have := hl.1 k
      simp [flip, x] at this
    · have hji : j ≠ i := by rintro rfl; simp [hdiag] at hk
      have := hl.2 j k hk
      simp [flip, x, hji] at this
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rw [hx]
  simp [tripleFun, hn]

theorem triple_cert_card {I : Type} [Fintype I] (N : I → I → Finset (Fin 3))
    (hdiag : ∀ i, N i i = ∅) (i : I) :
    (tripleCert N i).card = 3 + ∑ j, (N i j).card := by
  classical
  have h (j : I) :
      (∑ k : Fin 3, if j = i ∨ k ∈ N i j then 1 else 0 : ℕ) =
      (if j = i then 3 else 0) + (N i j).card := by
    by_cases hj : j = i
    · subst j
      simp [hdiag]
    · simp [hj, ← Finset.sum_filter]
  rw [tripleCert, Finset.card_eq_sum_ones, Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp
```
