```lean
private theorem assembly_budget (a : ℕ) (ha : 2 ≤ a) :
    (a - 1)^2 + (a * (a - 1) + 1) * ((a - 1) * (a - 1)^2) ≤ a^5 := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, a = n + 2 := ⟨a - 2, by omega⟩
  rw [show n + 2 - 1 = n + 1 by omega]
  ring_nf
  omega

private theorem assembly_fiber {b d q : ℕ} (S : Finset (Fin b))
    (f : Fin b → Fin (d + 1)) (h : S.card + (d + 1) * q ≤ b) :
    ∃ t : Fin (d + 1), q ≤ ((Finset.univ \ S).filter (fun j => f j = t)).card := by
  classical
  let T := Finset.univ \ S
  have hT : T.card = b - S.card := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
    simp
  have hsum : (∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card) = T.card := by
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    simp
  by_contra! hsmall
  have hlt : (∑ t : Fin (d + 1), (T.filter (fun j => f j = t)).card) <
      ∑ _t : Fin (d + 1), q :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun t _ => hsmall t)
  rw [hsum] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  omega
```
