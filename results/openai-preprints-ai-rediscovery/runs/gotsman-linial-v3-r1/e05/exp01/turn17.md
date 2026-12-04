```lean
theorem scCoordinateCover {α : Type*} [DecidableEq α]
    (V C : Finset α) (N : α → Finset α) (Δ r : ℕ)
    (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hdeg : ∀ i ∈ V \ C, (N i).card ≤ Δ)
    (hind : ∀ I ⊆ V \ C,
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ∉ N i) → I.card ≤ r) :
    V.card ≤ C.card + r*(Δ+1) := by
  classical
  let W := V \ C
  let good := fun I : Finset α => ∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ∉ N i
  let A := W.powerset.filter good
  have he : ∅ ∈ A := by simp [A, good]
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image A Finset.card ⟨∅, he⟩
  have hIW : I ⊆ W := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
  have hg : good I := (Finset.mem_filter.mp hI).2
  have hc : W ⊆ I.biUnion (fun i => insert i (N i)) := by
    intro x hx
    by_cases hxi : x ∈ I
    · exact Finset.mem_biUnion.mpr ⟨x, hxi, Finset.mem_insert_self _ _⟩
    · by_contra hn
      have hno (i) (hi : i ∈ I) : x ∉ N i := fun hadj =>
        hn (Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_insert_of_mem hadj⟩)
      have hg' : good (insert x I) := by
        intro i hi j hj hne
        by_cases hix : i = x
        · subst i
          have hjI : j ∈ I := (Finset.mem_insert.mp hj).resolve_left hne.symm
          exact fun h => hno j hjI (hsym _ _ h)
        · have hiI := (Finset.mem_insert.mp hi).resolve_left hix
          by_cases hjx : j = x
          · subst j
            exact hno i hiI
          · exact hg i hiI j ((Finset.mem_insert.mp hj).resolve_left hjx) hne
      have hin : insert x I ∈ A := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hx hIW), hg'⟩
      have hle := hmax (insert x I) hin
      simp [Finset.card_insert_of_notMem hxi] at hle
  have hW : W.card ≤ r*(Δ+1) := calc
    _ ≤ _ := Finset.card_le_card hc
    _ ≤ ∑ i ∈ I, (insert i (N i)).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ I, (Δ+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := hdeg i (hIW hi)
      by_cases hh : i ∈ N i <;> simp [hh] <;> omega
    _ = I.card * (Δ+1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hind I hIW hg)
  have hsub : V ⊆ C ∪ W := by
    intro x hx
    by_cases hh : x ∈ C
    · exact Finset.mem_union.mpr (Or.inl hh)
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx,hh⟩))
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hW _))

theorem scEndpointJunta {α : Type*} [DecidableEq α]
    (V C : Finset α) (N : α → Finset α) (d : ℕ) (hd : 1 ≤ d)
    (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hC : C.card ≤ 8*d) (hD : ∀ i ∈ V \ C, (N i).card ≤ 2*(d-1))
    (hind : ∀ I ⊆ V \ C,
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ∉ N i) → I.card ≤ 8) :
    V.card + 8 ≤ 24*d := by
  have h := scCoordinateCover V C N _ _ hsym hD hind
  omega

theorem scJuntaFluxBound (B ρ m n K d : ℝ)
    (hρ : 0 < ρ) (hm : 0 ≤ m)
    (hV : m ≤ n) (hJ : m ≤ K*d) (hB : B ≤ m*ρ) :
    B ≤ ρ * Real.sqrt (K*d) * Real.sqrt n := by
  have h := mul_le_mul (Real.sqrt_le_sqrt hJ) (Real.sqrt_le_sqrt hV)
    (Real.sqrt_nonneg m) (Real.sqrt_nonneg (K*d))
  rw [← sq, Real.sq_sqrt hm] at h
  calc
    B ≤ m*ρ := hB
    _ ≤ (Real.sqrt (K*d) * Real.sqrt n)*ρ := mul_le_mul_of_nonneg_right h hρ.le
    _ = _ := by ring

-- The same cover iterates at any fixed positive deficit below twice
-- minimum. Its multiplier depends on the deficit, not on the degree.
theorem scDeficitJuntaStep {α : Type*} [DecidableEq α]
    (V C : Finset α) (N : α → Finset α) (d s r K : ℕ)
    (hd : 1 ≤ d) (hK : 1 ≤ K)
    (hsym : ∀ i j, j ∈ N i → i ∈ N j)
    (hC : C.card ≤ (s+1)*d)
    (hD : ∀ i ∈ V \ C, (N i).card ≤ K*(d-1))
    (hind : ∀ I ⊆ V \ C,
      (∀ i ∈ I, ∀ j ∈ I, i ≠ j → j ∉ N i) → I.card ≤ r) :
    V.card ≤ (s+1+r*K)*d := by
  have h := scCoordinateCover V C N _ _ hsym hD hind
  have hk : K*(d-1)+1 ≤ K*d := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    simp [Nat.mul_succ]
    omega
  calc
    V.card ≤ C.card + r*(K*(d-1)+1) := h
    _ ≤ (s+1)*d + r*(K*d) := Nat.add_le_add hC (Nat.mul_le_mul_left _ hk)
    _ = _ := by ring
```
